theory Rescue_Drone_checkRefinementExample
  imports
    "Rescue_Drone.Rescue_Untimed"
    "Test_Generation.TestGen"
    Rescue_Mutant_1
    Rescue_Mutant_2
    Rescue_Mutant_3
    Rescue_Mutant_4
    Rescue_Mutant_5
    Rescue_Mutant_6
begin

section \<open>Untimed checkRefinement results\<close>

text \<open>The original is the untimed Rescue module with LV set to one. For Mutants 2, 4 and 5 checkRefinement
  returns a trace of the mutant that the original does not have; for Mutants 1, 3 and 6 rct_refine gives no
  proof and obtainCounterexample no trace (TODO below). Mutant 6 first differs from the original at the
  eleventh event, so testgen_trace_depth is eleven, one more than the default.\<close>

declare [[testgen_timeout = 15000]]
declare [[testgen_trace_depth = 11]]

declare
  Rescue_Untimed.Rescue.SSTOP_def [rct_defs]
  Rescue_Untimed.Rescue.CALL__move_def [rct_defs]
  Rescue_Untimed.Rescue.CALL__turnBack_def [rct_defs]
  Rescue_Untimed.Rescue.Termination_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Termination_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.During_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Behaviour_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Termination_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.During_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Behaviour_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Termination_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.During_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Behaviour_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Termination_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.During_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Behaviour_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.composeNodes_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.ncCoreBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.ncBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.machineBody_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.varMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.stateful_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.sharedVarMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.stm_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.composeMachines_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.crtlMemory_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.controller_action_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.modMemory_action_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.controller_proc_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.composeControllers_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.modMemory_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.RCModule_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Untimed.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Activation_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Active_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Activation_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Active_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Exiting_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Activation_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Active_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Exiting_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Activation_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Active_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Exiting_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Untimed.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Activation_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Active_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Exiting_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Trans_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Untimed.Rescue.Trans_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.Transc_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Untimed.Rescue.Transc_stm_ref0_Finder_Rescue_def [rct_defs]

declare
  Rescue_Untimed.Rescue.enteredSS_in_stmbd_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Untimed.Rescue.renameTriggerEvents_stm_ref0_Finder_Rescue_def [rct_defs]

ML \<open>
fun expect_counterexample thy name spec impl expected =
  let
    val ctxt = Named_Target.theory_init thy
    val (result, _) = Timeout.apply (Time.fromSeconds 120)
      (fn () => checkRefinement ctxt spec impl) ()
    fun show_trace trace = commas (map (Syntax.string_of_term ctxt) trace)
  in
    case result of
      SOME (SOME trace) =>
        if eq_list (op aconv) (trace, HOLogic.dest_list expected) then
          writeln (name ^ ": " ^ show_trace trace)
        else error (name ^ ": unexpected trace: " ^ show_trace trace)
    | SOME NONE => error (name ^ ": no counterexample returned")
    | NONE => error (name ^ ": refinement proved")
  end

fun expect_no_trace thy name spec impl =
  let
    val ctxt = Named_Target.theory_init thy
    val (result, _) = Timeout.apply (Time.fromSeconds 120)
      (fn () => checkRefinement ctxt spec impl) ()
    fun show_trace trace = commas (map (Syntax.string_of_term ctxt) trace)
  in
    case result of
      SOME NONE => writeln (name ^ ": no counterexample returned")
    | SOME (SOME trace) => error (name ^ ": unexpected trace: " ^ show_trace trace)
    | NONE => error (name ^ ": refinement proved")
  end
\<close>

subsection \<open>Check refinement of model against itself\<close>

text \<open>rct_refine proves that the original model refines itself.\<close>

lemma self_refinement:
  "ref_by Rescue_Untimed.Rescue.Rescue
    Rescue_Untimed.Rescue.Rescue"
  by rct_refine

(* TODO: obtainCounterexample returns no trace for Mutants 1, 3 and 6. The entry action of Delivering is
   wait(DELIVERY), an external choice with the branch Skip, and initial_events' (Codegen.thy) gives such a choice
   no final state, so the hidden events that follow the wait are never tried. *)

subsection \<open>Mutant 1\<close>

(* transition t1: target Looking changed to Delivering (RescueDrone_mTransTarget_Output0, RescueDrone_mTransTarget_Output6) *)

declare
  Rescue_Mutant_1.Rescue.SSTOP_def [rct_defs]
  Rescue_Mutant_1.Rescue.CALL__move_def [rct_defs]
  Rescue_Mutant_1.Rescue.CALL__turnBack_def [rct_defs]
  Rescue_Mutant_1.Rescue.Termination_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Termination_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.During_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Behaviour_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Termination_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.During_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Behaviour_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Termination_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.During_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Behaviour_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Termination_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.During_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Behaviour_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.composeNodes_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.ncCoreBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.ncBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.machineBody_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.varMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.stateful_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.sharedVarMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.stm_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.composeMachines_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.crtlMemory_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.controller_action_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.modMemory_action_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.controller_proc_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.composeControllers_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.modMemory_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.RCModule_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_1.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Activation_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Active_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Activation_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Active_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Exiting_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Activation_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Active_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Exiting_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Activation_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Active_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Exiting_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_1.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Activation_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Active_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Exiting_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Trans_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_1.Rescue.Trans_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_1.Rescue.Transc_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_1.Rescue.Transc_stm_ref0_Finder_Rescue_def [rct_defs]

ML \<open>
  expect_no_trace \<^theory> "Mutant 1"
    @{term Rescue_Untimed.Rescue.Rescue}
    @{term Rescue_Mutant_1.Rescue.Rescue}
\<close>

subsection \<open>Mutant 2\<close>

(* transition t1: target Looking changed to Off (RescueDrone_mTransTarget_Output2) *)

declare
  Rescue_Mutant_2.Rescue.SSTOP_def [rct_defs]
  Rescue_Mutant_2.Rescue.CALL__move_def [rct_defs]
  Rescue_Mutant_2.Rescue.CALL__turnBack_def [rct_defs]
  Rescue_Mutant_2.Rescue.Termination_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Termination_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.During_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Behaviour_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Termination_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.During_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Behaviour_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Termination_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.During_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Behaviour_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Termination_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.During_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Behaviour_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.composeNodes_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.ncCoreBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.ncBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.machineBody_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.varMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.stateful_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.sharedVarMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.stm_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.composeMachines_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.crtlMemory_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.controller_action_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.modMemory_action_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.controller_proc_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.composeControllers_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.modMemory_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.RCModule_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_2.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Activation_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Active_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Activation_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Active_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Exiting_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Activation_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Active_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Exiting_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Activation_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Active_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Exiting_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_2.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Activation_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Active_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Exiting_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Trans_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_2.Rescue.Trans_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_2.Rescue.Transc_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_2.Rescue.Transc_stm_ref0_Finder_Rescue_def [rct_defs]

ML \<open>
  expect_counterexample \<^theory> "Mutant 2"
    @{term Rescue_Untimed.Rescue.Rescue}
    @{term Rescue_Mutant_2.Rescue.Rescue}
    @{term "[takeoff_out_C (), takeoff_out_C ()]"}
\<close>

subsection \<open>Mutant 3\<close>

(* transition t3: target Returning changed to Delivering (RescueDrone_mTransTarget_Output3) *)

declare
  Rescue_Mutant_3.Rescue.SSTOP_def [rct_defs]
  Rescue_Mutant_3.Rescue.CALL__move_def [rct_defs]
  Rescue_Mutant_3.Rescue.CALL__turnBack_def [rct_defs]
  Rescue_Mutant_3.Rescue.Termination_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Termination_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.During_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Behaviour_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Termination_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.During_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Behaviour_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Termination_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.During_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Behaviour_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Termination_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.During_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Behaviour_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.composeNodes_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.ncCoreBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.ncBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.machineBody_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.varMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.stateful_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.sharedVarMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.stm_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.composeMachines_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.crtlMemory_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.controller_action_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.modMemory_action_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.controller_proc_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.composeControllers_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.modMemory_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.RCModule_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_3.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Activation_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Active_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Activation_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Active_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Exiting_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Activation_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Active_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Exiting_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Activation_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Active_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Exiting_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_3.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Activation_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Active_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Exiting_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Trans_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_3.Rescue.Trans_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_3.Rescue.Transc_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_3.Rescue.Transc_stm_ref0_Finder_Rescue_def [rct_defs]

ML \<open>
  expect_no_trace \<^theory> "Mutant 3"
    @{term Rescue_Untimed.Rescue.Rescue}
    @{term Rescue_Mutant_3.Rescue.Rescue}
\<close>

subsection \<open>Mutant 4\<close>

(* transition t1: target Looking changed to Returning (RescueDrone_mTransTarget_Output5) *)

declare
  Rescue_Mutant_4.Rescue.SSTOP_def [rct_defs]
  Rescue_Mutant_4.Rescue.CALL__move_def [rct_defs]
  Rescue_Mutant_4.Rescue.CALL__turnBack_def [rct_defs]
  Rescue_Mutant_4.Rescue.Termination_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Termination_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.During_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Behaviour_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Termination_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.During_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Behaviour_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Termination_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.During_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Behaviour_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Termination_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.During_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Behaviour_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.composeNodes_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.ncCoreBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.ncBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.machineBody_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.varMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.stateful_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.sharedVarMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.stm_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.composeMachines_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.crtlMemory_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.controller_action_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.modMemory_action_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.controller_proc_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.composeControllers_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.modMemory_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.RCModule_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_4.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Activation_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Active_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Activation_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Active_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Exiting_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Activation_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Active_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Exiting_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Activation_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Active_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Exiting_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_4.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Activation_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Active_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Exiting_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Trans_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_4.Rescue.Trans_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_4.Rescue.Transc_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_4.Rescue.Transc_stm_ref0_Finder_Rescue_def [rct_defs]

ML \<open>
  expect_counterexample \<^theory> "Mutant 4"
    @{term Rescue_Untimed.Rescue.Rescue}
    @{term Rescue_Mutant_4.Rescue.Rescue}
    @{term "[takeoff_out_C (), origin_in_C ()]"}
\<close>

subsection \<open>Mutant 5\<close>

(* transition t0: target Off changed to Returning (RescueDrone_mTransTarget_Output8) *)

declare
  Rescue_Mutant_5.Rescue.SSTOP_def [rct_defs]
  Rescue_Mutant_5.Rescue.CALL__move_def [rct_defs]
  Rescue_Mutant_5.Rescue.CALL__turnBack_def [rct_defs]
  Rescue_Mutant_5.Rescue.Termination_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Termination_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.During_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Behaviour_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Termination_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.During_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Behaviour_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Termination_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.During_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Behaviour_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Termination_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.During_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Behaviour_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.composeNodes_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.ncCoreBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.ncBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.machineBody_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.varMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.stateful_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.sharedVarMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.stm_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.composeMachines_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.crtlMemory_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.controller_action_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.modMemory_action_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.controller_proc_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.composeControllers_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.modMemory_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.RCModule_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_5.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Activation_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Active_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Activation_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Active_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Exiting_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Activation_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Active_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Exiting_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Activation_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Active_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Exiting_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_5.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Activation_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Active_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Exiting_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Trans_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_5.Rescue.Trans_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_5.Rescue.Transc_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_5.Rescue.Transc_stm_ref0_Finder_Rescue_def [rct_defs]

ML \<open>
  expect_counterexample \<^theory> "Mutant 5"
    @{term Rescue_Untimed.Rescue.Rescue}
    @{term Rescue_Mutant_5.Rescue.Rescue}
    @{term "[origin_in_C ()]"}
\<close>

subsection \<open>Mutant 6\<close>

(* transition t4: target Off changed to Looking (RescueDrone_mTransTarget_Output9) *)

declare
  Rescue_Mutant_6.Rescue.SSTOP_def [rct_defs]
  Rescue_Mutant_6.Rescue.CALL__move_def [rct_defs]
  Rescue_Mutant_6.Rescue.CALL__turnBack_def [rct_defs]
  Rescue_Mutant_6.Rescue.Termination_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Termination_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.During_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Behaviour_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Termination_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.During_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Behaviour_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Termination_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.During_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Behaviour_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Termination_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.During_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Behaviour_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.composeNodes_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.ncCoreBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.ncBehaviour_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.machineBody_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.varMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.stateful_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.sharedVarMemory_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.stm_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.composeMachines_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.crtlMemory_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.controller_action_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.modMemory_action_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.controller_proc_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.composeControllers_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.modMemory_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.RCModule_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_6.Rescue.InactiveJct_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Activation_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Active_i0_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Activation_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Active_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Exiting_Off_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Activation_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Active_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Exiting_Looking_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Activation_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Active_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Exiting_Delivering_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_6.Rescue.Inactive_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Activation_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Active_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Exiting_Returning_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Trans_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_6.Rescue.Trans_stm_ref0_Finder_Rescue_def [rct_defs]
  Rescue_Mutant_6.Rescue.Transc_stm_ref0_Finder_Rescue_rec_fun_def [rct_defs]
  Rescue_Mutant_6.Rescue.Transc_stm_ref0_Finder_Rescue_def [rct_defs]

ML \<open>
  expect_no_trace \<^theory> "Mutant 6"
    @{term Rescue_Untimed.Rescue.Rescue}
    @{term Rescue_Mutant_6.Rescue.Rescue}
\<close>

end
