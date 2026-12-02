theory Rescue_Mutant_5
  imports "Rescue_Drone.Rescue_Untimed"
begin

(* Mutant 5 changes the target of transition t0 from Off to Returning. *)

setup \<open>fn thy =>
  let
    val shared = map (prefix "Rescue_Untimed.Rescue.")
      ["enteredSS_in_stmbd_stm_ref0_Finder_Rescue",
       "renameTriggerEvents_stm_ref0_Finder_Rescue"]
  in
    fold (Sign.hide_const false)
      (map #1 (#constants (Consts.dest (Sign.consts_of thy)))
        |> filter (String.isPrefix "Rescue_Untimed.Rescue.")
        |> filter_out (member (op =) shared)) thy
  end\<close>

(* namespace to avoid conflict with mutant/original robochart model *)
setup \<open>Sign.add_path "Rescue"\<close>

abbreviation "assume b Q P \<equiv> (if b then P else aviol \<rightarrow> Q)"

(* SSTOP is defined as an lfp directly, since recursive cannot unfold a block that refers to
   a process from an earlier recursive block. SSTOP_unfold restates the original equation. *)
definition SSTOP :: "(mychan, unit) cyphyaction" where
"SSTOP = (\<nu> X. share \<rightarrow> X)"

lemma SSTOP_unfold: "SSTOP = share  \<rightarrow>  SSTOP"
  unfolding SSTOP_def by (rule lfp_unfold, rule monoI, rule cSync_mono, assumption)

definition CALL__move :: "nat \<Rightarrow> (mychan, unit) cyphyaction" where
" CALL__move(lv) = 	((moveCall\<^bold>.lv \<rightarrow> Skip)) "

definition CALL__turnBack :: "(mychan, unit) cyphyaction" where
" CALL__turnBack = 	(turnBackCall \<rightarrow> Skip) "

definition Termination_i0_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Termination_i0_stm_ref0_Finder_Rescue = 	(terminate \<rightarrow> Skip) "

recursive
  InactiveJct_i0_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Activation_i0_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Active_i0_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction"
where
" InactiveJct_i0_stm_ref0_Finder_Rescue = 	(SSTOP \<triangle> (Activation_i0_stm_ref0_Finder_Rescue
                                             	  \<box>
                                             	  Termination_i0_stm_ref0_Finder_Rescue)) " |

" Activation_i0_stm_ref0_Finder_Rescue = 	(enter_i0_stm_ref0_Finder_Rescue \<rightarrow> Active_i0_stm_ref0_Finder_Rescue) " |

" Active_i0_stm_ref0_Finder_Rescue = 	((SSTOP \<triangle> (interrupt_i0_stm_ref0_Finder_Rescue \<rightarrow> Skip));; InactiveJct_i0_stm_ref0_Finder_Rescue) "

definition Termination_Off_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Termination_Off_stm_ref0_Finder_Rescue = 	(terminate \<rightarrow> Skip) "

definition During_Off_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" During_Off_stm_ref0_Finder_Rescue = 	((Skip;; SSTOP) \<triangle> (interrupt_Off_stm_ref0_Finder_Rescue \<rightarrow> Skip)) "

definition Behaviour_Off_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Behaviour_Off_stm_ref0_Finder_Rescue = 	(entered_Off_stm_ref0_Finder_Rescue \<rightarrow> During_Off_stm_ref0_Finder_Rescue) "

recursive
  Inactive_Off_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Activation_Off_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Active_Off_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Exiting_Off_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction"
where
" Inactive_Off_stm_ref0_Finder_Rescue = 	(SSTOP \<triangle> (Activation_Off_stm_ref0_Finder_Rescue
                                           	  \<box>
                                           	  Termination_Off_stm_ref0_Finder_Rescue)) " |

" Activation_Off_stm_ref0_Finder_Rescue = 	(enter_Off_stm_ref0_Finder_Rescue \<rightarrow> Active_Off_stm_ref0_Finder_Rescue) " |

" Active_Off_stm_ref0_Finder_Rescue = 	(Skip;; (Behaviour_Off_stm_ref0_Finder_Rescue;; Exiting_Off_stm_ref0_Finder_Rescue)) " |

" Exiting_Off_stm_ref0_Finder_Rescue = 	((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (Skip;; ((SSTOP \<triangle> (exited_stm_ref0_Finder_Rescue \<rightarrow> Skip));; Inactive_Off_stm_ref0_Finder_Rescue))) "

definition Termination_Looking_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Termination_Looking_stm_ref0_Finder_Rescue = 	(terminate \<rightarrow> Skip) "

definition During_Looking_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" During_Looking_stm_ref0_Finder_Rescue = 	((Skip;; SSTOP) \<triangle> (interrupt_Looking_stm_ref0_Finder_Rescue \<rightarrow> Skip)) "

definition Behaviour_Looking_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Behaviour_Looking_stm_ref0_Finder_Rescue = 	(entered_Looking_stm_ref0_Finder_Rescue \<rightarrow> During_Looking_stm_ref0_Finder_Rescue) "

recursive
  Inactive_Looking_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Activation_Looking_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Active_Looking_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Exiting_Looking_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction"
where
" Inactive_Looking_stm_ref0_Finder_Rescue = 	(SSTOP \<triangle> (Activation_Looking_stm_ref0_Finder_Rescue
                                               	  \<box>
                                               	  Termination_Looking_stm_ref0_Finder_Rescue)) " |

" Activation_Looking_stm_ref0_Finder_Rescue = 	(enter_Looking_stm_ref0_Finder_Rescue \<rightarrow> Active_Looking_stm_ref0_Finder_Rescue) " |

" Active_Looking_stm_ref0_Finder_Rescue = 	(CALL__move(LV_stm_ref0_Finder_Rescue);; (Behaviour_Looking_stm_ref0_Finder_Rescue;; Exiting_Looking_stm_ref0_Finder_Rescue)) " |

" Exiting_Looking_stm_ref0_Finder_Rescue = 	((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (Skip;; ((SSTOP \<triangle> (exited_stm_ref0_Finder_Rescue \<rightarrow> Skip));; Inactive_Looking_stm_ref0_Finder_Rescue))) "

definition Termination_Delivering_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Termination_Delivering_stm_ref0_Finder_Rescue = 	(terminate \<rightarrow> Skip) "

definition During_Delivering_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" During_Delivering_stm_ref0_Finder_Rescue = 	((Skip;; SSTOP) \<triangle> (interrupt_Delivering_stm_ref0_Finder_Rescue \<rightarrow> Skip)) "

definition Behaviour_Delivering_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Behaviour_Delivering_stm_ref0_Finder_Rescue = 	(entered_Delivering_stm_ref0_Finder_Rescue \<rightarrow> During_Delivering_stm_ref0_Finder_Rescue) "

recursive
  Inactive_Delivering_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Activation_Delivering_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Active_Delivering_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Exiting_Delivering_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction"
where
" Inactive_Delivering_stm_ref0_Finder_Rescue = 	(SSTOP \<triangle> (Activation_Delivering_stm_ref0_Finder_Rescue
                                                  	  \<box>
                                                  	  Termination_Delivering_stm_ref0_Finder_Rescue)) " |

" Activation_Delivering_stm_ref0_Finder_Rescue = 	(enter_Delivering_stm_ref0_Finder_Rescue \<rightarrow> Active_Delivering_stm_ref0_Finder_Rescue) " |

" Active_Delivering_stm_ref0_Finder_Rescue = 	((SSTOP \<triangle> Skip);; (Behaviour_Delivering_stm_ref0_Finder_Rescue;; Exiting_Delivering_stm_ref0_Finder_Rescue)) " |

" Exiting_Delivering_stm_ref0_Finder_Rescue = 	((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (Skip;; ((SSTOP \<triangle> (exited_stm_ref0_Finder_Rescue \<rightarrow> Skip));; Inactive_Delivering_stm_ref0_Finder_Rescue))) "

definition Termination_Returning_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Termination_Returning_stm_ref0_Finder_Rescue = 	(terminate \<rightarrow> Skip) "

definition During_Returning_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" During_Returning_stm_ref0_Finder_Rescue = 	((Skip;; SSTOP) \<triangle> (interrupt_Returning_stm_ref0_Finder_Rescue \<rightarrow> Skip)) "

definition Behaviour_Returning_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" Behaviour_Returning_stm_ref0_Finder_Rescue = 	(entered_Returning_stm_ref0_Finder_Rescue \<rightarrow> During_Returning_stm_ref0_Finder_Rescue) "

recursive
  Inactive_Returning_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Activation_Returning_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Active_Returning_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" and
  Exiting_Returning_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction"
where
" Inactive_Returning_stm_ref0_Finder_Rescue = 	(SSTOP \<triangle> (Activation_Returning_stm_ref0_Finder_Rescue
                                                 	  \<box>
                                                 	  Termination_Returning_stm_ref0_Finder_Rescue)) " |

" Activation_Returning_stm_ref0_Finder_Rescue = 	(enter_Returning_stm_ref0_Finder_Rescue \<rightarrow> Active_Returning_stm_ref0_Finder_Rescue) " |

" Active_Returning_stm_ref0_Finder_Rescue = 	(Skip;; (Behaviour_Returning_stm_ref0_Finder_Rescue;; Exiting_Returning_stm_ref0_Finder_Rescue)) " |

" Exiting_Returning_stm_ref0_Finder_Rescue = 	((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (Skip;; ((SSTOP \<triangle> (exited_stm_ref0_Finder_Rescue \<rightarrow> Skip));; Inactive_Returning_stm_ref0_Finder_Rescue))) "

definition composeNodes_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" composeNodes_stm_ref0_Finder_Rescue = 	((((Inactive_Looking_stm_ref0_Finder_Rescue
                                           	  \<lbrakk> \<^bold>0 | \<lbrace> share,terminate \<rbrace> | \<^bold>0 \<rbrakk> 
                                           	  Inactive_Delivering_stm_ref0_Finder_Rescue)
                                           	  \<lbrakk> \<^bold>0 | \<lbrace> share,terminate \<rbrace> | \<^bold>0 \<rbrakk> 
                                           	  InactiveJct_i0_stm_ref0_Finder_Rescue)
                                           	  \<lbrakk> \<^bold>0 | \<lbrace> share,terminate \<rbrace> | \<^bold>0 \<rbrakk> 
                                           	  Inactive_Returning_stm_ref0_Finder_Rescue)
                                           	  \<lbrakk> \<^bold>0 | \<lbrace> share,terminate \<rbrace> | \<^bold>0 \<rbrakk> 
                                           	  Inactive_Off_stm_ref0_Finder_Rescue) "

recursive
  Trans_stm_ref0_Finder_Rescue :: "NIDS_stm_ref0_Finder_Rescue \<Rightarrow> (mychan, unit) cyphyaction"
where
" Trans_stm_ref0_Finder_Rescue(n__id) = 	((assume True (Trans_stm_ref0_Finder_Rescue(n__id)) ((((((((n__id = NID_Off_stm_ref0_Finder_Rescue) \<^bold>& (((internal__stm_ref0_Finder_Rescue\<^bold>.NID_Off_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> ((SSTOP \<triangle> (takeoff_out \<rightarrow> Skip));; (SSTOP \<triangle> Skip)));; (enter_Looking_stm_ref0_Finder_Rescue \<rightarrow> Trans_stm_ref0_Finder_Rescue(NID_Looking_stm_ref0_Finder_Rescue))))))))
                                       	  \<box>
                                        	  ((n__id = NID_Looking_stm_ref0_Finder_Rescue) \<^bold>& (((found_stm_ref0_Finder_Rescue__in\<^bold>.NID_Looking_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> (SSTOP \<triangle> (land_out \<rightarrow> Skip)));; (enter_Delivering_stm_ref0_Finder_Rescue \<rightarrow> Trans_stm_ref0_Finder_Rescue(NID_Delivering_stm_ref0_Finder_Rescue)))))))))
                                       	  \<box>
                                        	  ((n__id = NID_Delivering_stm_ref0_Finder_Rescue) \<^bold>& (((internal__stm_ref0_Finder_Rescue\<^bold>.NID_Delivering_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> ((SSTOP \<triangle> (takeoff_out \<rightarrow> Skip));; ((SSTOP \<triangle> Skip);; (CALL__turnBack;; ((SSTOP \<triangle> Skip);; CALL__move(LV_stm_ref0_Finder_Rescue))))));; (enter_Returning_stm_ref0_Finder_Rescue \<rightarrow> Trans_stm_ref0_Finder_Rescue(NID_Returning_stm_ref0_Finder_Rescue)))))))))
                                       	  \<box>
                                        	  ((n__id = NID_i0_stm_ref0_Finder_Rescue) \<^bold>& (((internal__stm_ref0_Finder_Rescue\<^bold>.NID_i0_stm_ref0_Finder_Rescue \<rightarrow> Skip);; (enter_Returning_stm_ref0_Finder_Rescue \<rightarrow> Trans_stm_ref0_Finder_Rescue(NID_Returning_stm_ref0_Finder_Rescue))))))
                                       	  \<box>
                                        	  ((n__id = NID_Returning_stm_ref0_Finder_Rescue) \<^bold>& (((origin_stm_ref0_Finder_Rescue__in\<^bold>.NID_Returning_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> (CALL__turnBack;; ((SSTOP \<triangle> Skip);; (SSTOP \<triangle> (land_out \<rightarrow> Skip)))));; (enter_Off_stm_ref0_Finder_Rescue \<rightarrow> Trans_stm_ref0_Finder_Rescue(NID_Off_stm_ref0_Finder_Rescue)))))))))
                                       	  \<box>
                                        	  (share \<rightarrow> Trans_stm_ref0_Finder_Rescue(n__id)))
                                       	  \<box>
                                       	  (((interrupt_stm_ref0_Finder_Rescue \<rightarrow> (SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip)));; (SSTOP \<triangle> (exited_stm_ref0_Finder_Rescue \<rightarrow> (terminate \<rightarrow> Skip))))
                                       	  \<box>
                                       	  (terminate \<rightarrow> Skip))))) "

recursive
  Transc_stm_ref0_Finder_Rescue :: "NIDS_stm_ref0_Finder_Rescue \<Rightarrow> (mychan, unit) cyphyaction"
where
" Transc_stm_ref0_Finder_Rescue(n__id) = 	((assume True (Transc_stm_ref0_Finder_Rescue(n__id)) ((((((n__id = NID_Off_stm_ref0_Finder_Rescue) \<^bold>& (((internal__stm_ref0_Finder_Rescue\<^bold>.NID_Off_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> ((SSTOP \<triangle> (takeoff_out \<rightarrow> Skip));; (SSTOP \<triangle> Skip)));; (enter_Looking_stm_ref0_Finder_Rescue \<rightarrow> Transc_stm_ref0_Finder_Rescue(NID_Looking_stm_ref0_Finder_Rescue))))))))
                                        	  \<box>
                                         	  ((n__id = NID_Looking_stm_ref0_Finder_Rescue) \<^bold>& (((found_stm_ref0_Finder_Rescue__in\<^bold>.NID_Looking_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> (SSTOP \<triangle> (land_out \<rightarrow> Skip)));; (enter_Delivering_stm_ref0_Finder_Rescue \<rightarrow> Transc_stm_ref0_Finder_Rescue(NID_Delivering_stm_ref0_Finder_Rescue)))))))))
                                        	  \<box>
                                         	  ((n__id = NID_Delivering_stm_ref0_Finder_Rescue) \<^bold>& (((internal__stm_ref0_Finder_Rescue\<^bold>.NID_Delivering_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> ((SSTOP \<triangle> (takeoff_out \<rightarrow> Skip));; ((SSTOP \<triangle> Skip);; (CALL__turnBack;; ((SSTOP \<triangle> Skip);; CALL__move(LV_stm_ref0_Finder_Rescue))))));; (enter_Returning_stm_ref0_Finder_Rescue \<rightarrow> Transc_stm_ref0_Finder_Rescue(NID_Returning_stm_ref0_Finder_Rescue)))))))))
                                        	  \<box>
                                         	  ((n__id = NID_i0_stm_ref0_Finder_Rescue) \<^bold>& (((internal__stm_ref0_Finder_Rescue\<^bold>.NID_i0_stm_ref0_Finder_Rescue \<rightarrow> Skip);; (enter_Returning_stm_ref0_Finder_Rescue \<rightarrow> Transc_stm_ref0_Finder_Rescue(NID_Returning_stm_ref0_Finder_Rescue))))))
                                        	  \<box>
                                         	  ((n__id = NID_Returning_stm_ref0_Finder_Rescue) \<^bold>& (((origin_stm_ref0_Finder_Rescue__in\<^bold>.NID_Returning_stm_ref0_Finder_Rescue \<rightarrow> Skip);; ((SSTOP \<triangle> (exit_stm_ref0_Finder_Rescue \<rightarrow> Skip));; (SSTOP \<triangle> ((exited_stm_ref0_Finder_Rescue \<rightarrow> (CALL__turnBack;; ((SSTOP \<triangle> Skip);; (SSTOP \<triangle> (land_out \<rightarrow> Skip)))));; (enter_Off_stm_ref0_Finder_Rescue \<rightarrow> Transc_stm_ref0_Finder_Rescue(NID_Off_stm_ref0_Finder_Rescue))))))))))) "

definition ncCoreBehaviour_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" ncCoreBehaviour_stm_ref0_Finder_Rescue = 	((cRename \<lbrace> share \<mapsto> share \<rbrace> ((cRename \<lbrace> interrupt_Off_stm_ref0_Finder_Rescue \<mapsto> internal__stm_ref0_Finder_Rescue\<^bold>.NID_Off_stm_ref0_Finder_Rescue,
                                           	     interrupt_Looking_stm_ref0_Finder_Rescue \<mapsto> found_stm_ref0_Finder_Rescue__in\<^bold>.NID_Looking_stm_ref0_Finder_Rescue,
                                              	     interrupt_Delivering_stm_ref0_Finder_Rescue \<mapsto> internal__stm_ref0_Finder_Rescue\<^bold>.NID_Delivering_stm_ref0_Finder_Rescue,
                                              	     interrupt_i0_stm_ref0_Finder_Rescue \<mapsto> internal__stm_ref0_Finder_Rescue\<^bold>.NID_i0_stm_ref0_Finder_Rescue,
                                           	     interrupt_Returning_stm_ref0_Finder_Rescue \<mapsto> origin_stm_ref0_Finder_Rescue__in\<^bold>.NID_Returning_stm_ref0_Finder_Rescue,
                                           	     interrupt_Off_stm_ref0_Finder_Rescue \<mapsto> interrupt_stm_ref0_Finder_Rescue,
                                           	     interrupt_Delivering_stm_ref0_Finder_Rescue \<mapsto> interrupt_stm_ref0_Finder_Rescue,
                                              	     interrupt_Returning_stm_ref0_Finder_Rescue \<mapsto> interrupt_stm_ref0_Finder_Rescue,
                                           	     interrupt_Looking_stm_ref0_Finder_Rescue \<mapsto> interrupt_stm_ref0_Finder_Rescue \<rbrace> (composeNodes_stm_ref0_Finder_Rescue))))
                                           	  \<lbrakk> \<^bold>0 | \<lbrace> enter_Delivering_stm_ref0_Finder_Rescue,enter_Returning_stm_ref0_Finder_Rescue,internal__stm_ref0_Finder_Rescue\<^bold>.NID_Off_stm_ref0_Finder_Rescue,enter_Off_stm_ref0_Finder_Rescue,origin_stm_ref0_Finder_Rescue__in\<^bold>.NID_Returning_stm_ref0_Finder_Rescue,internal__stm_ref0_Finder_Rescue\<^bold>.NID_Delivering_stm_ref0_Finder_Rescue,interrupt_stm_ref0_Finder_Rescue,enter_Looking_stm_ref0_Finder_Rescue,found_stm_ref0_Finder_Rescue__in\<^bold>.NID_Looking_stm_ref0_Finder_Rescue,internal__stm_ref0_Finder_Rescue\<^bold>.NID_i0_stm_ref0_Finder_Rescue,exited_stm_ref0_Finder_Rescue,exit_stm_ref0_Finder_Rescue,share,terminate,enter_i0_stm_ref0_Finder_Rescue \<rbrace> | \<^bold>0 \<rbrakk>
                                              	  (cRename \<lbrace> share \<mapsto> share \<rbrace> ((enter_i0_stm_ref0_Finder_Rescue \<rightarrow> Trans_stm_ref0_Finder_Rescue(NID_i0_stm_ref0_Finder_Rescue))))) "

definition ncBehaviour_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" ncBehaviour_stm_ref0_Finder_Rescue = 	(cRename renameTriggerEvents_stm_ref0_Finder_Rescue ((ncCoreBehaviour_stm_ref0_Finder_Rescue \<Zhide> \<lbrace> enter_i0_stm_ref0_Finder_Rescue,enter_Off_stm_ref0_Finder_Rescue,enter_Looking_stm_ref0_Finder_Rescue,enter_Delivering_stm_ref0_Finder_Rescue,enter_Returning_stm_ref0_Finder_Rescue,exit_stm_ref0_Finder_Rescue,exited_stm_ref0_Finder_Rescue,internal__stm_ref0_Finder_Rescue \<rbrace>))) "

definition machineBody_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" machineBody_stm_ref0_Finder_Rescue = 	((ncBehaviour_stm_ref0_Finder_Rescue
                                          	  \<lbrakk> \<^bold>0 | \<lbrace> interrupt_stm_ref0_Finder_Rescue \<rbrace> | \<^bold>0 \<rbrakk> 
                                          	  Skip) \<Zhide> enteredSS_in_stmbd_stm_ref0_Finder_Rescue) "

definition varMemory_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" varMemory_stm_ref0_Finder_Rescue = 	(terminate \<rightarrow> Skip) "

definition stateful_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" stateful_stm_ref0_Finder_Rescue = 	((machineBody_stm_ref0_Finder_Rescue
                                       	  \<lbrakk> \<^bold>0 | \<lbrace> terminate \<rbrace> | \<^bold>0 \<rbrakk> 
                                       	  varMemory_stm_ref0_Finder_Rescue) \<Zhide> ({} :: mychan set)) "

definition sharedVarMemory_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" sharedVarMemory_stm_ref0_Finder_Rescue = 	(terminate \<rightarrow> Skip) "

definition stm_stm_ref0_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" stm_stm_ref0_Finder_Rescue = 	((((cRename ({} :: mychan \<leftrightarrow> mychan) (((stateful_stm_ref0_Finder_Rescue \<Zhide> \<lbrace> terminate \<rbrace>);; (SSTOP \<triangle> (terminate \<rightarrow> Skip)))))
                                  	  \<lbrakk> \<^bold>0 | \<lbrace> share \<rbrace> | \<^bold>0 \<rbrakk>
                                  	  Skip)
                                  	  \<lbrakk> \<^bold>0 | \<lbrace> terminate \<rbrace> | \<^bold>0 \<rbrakk> 
                                  	  sharedVarMemory_stm_ref0_Finder_Rescue) \<Zhide> ({} :: mychan set)) "

definition composeMachines_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" composeMachines_Finder_Rescue = 	(cRename ({} :: mychan \<leftrightarrow> mychan) (stm_stm_ref0_Finder_Rescue)) "

definition crtlMemory_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" crtlMemory_Finder_Rescue = 	((terminate \<rightarrow> Skip)) "

definition controller_action_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" controller_action_Finder_Rescue = 	((composeMachines_Finder_Rescue
                                       	  \<lbrakk> \<^bold>0 | \<lbrace> terminate \<rbrace> | \<^bold>0 \<rbrakk> 
                                       	  crtlMemory_Finder_Rescue) \<Zhide> ({} :: mychan set)) "

definition modMemory_action_Rescue :: "(mychan, unit) cyphyaction" where
" modMemory_action_Rescue = 	((terminate \<rightarrow> Skip)) "

definition controller_proc_Finder_Rescue :: "(mychan, unit) cyphyaction" where
" controller_proc_Finder_Rescue = controller_action_Finder_Rescue "

definition composeControllers_Rescue :: "(mychan, unit) cyphyaction" where
" composeControllers_Rescue = (cRename ({} :: mychan \<leftrightarrow> mychan) (controller_proc_Finder_Rescue)) "

definition modMemory_Rescue :: "(mychan, unit) cyphyaction" where
" modMemory_Rescue = modMemory_action_Rescue "

definition RCModule_Rescue :: "(mychan, unit) cyphyaction" where
" RCModule_Rescue = ((modMemory_Rescue \<lbrakk> \<^bold>0 | ({} :: mychan set) | \<^bold>0 \<rbrakk> composeControllers_Rescue) \<Zhide> \<lbrace> terminate \<rbrace>) "

definition Rescue :: "(mychan, unit) cyphyaction" where
  "Rescue = RCModule_Rescue"

setup \<open>Sign.parent_path\<close>

end
