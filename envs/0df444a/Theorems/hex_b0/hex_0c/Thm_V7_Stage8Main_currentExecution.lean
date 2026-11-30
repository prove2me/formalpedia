-- Prove2me | Theorems.hex_b0.hex_0c.Thm_V7_Stage8Main_currentExecution
-- name    : V7.Stage8Main.currentExecution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:03:42.330116+00:00
-- url     : https://prove2.me/theorems/b00cce8b-854a-4f31-8770-7a8cd427a7ea
-- title:
--   Stage8 Main: current Execution
-- statement:
--   The Stage8 Main construction uses the current Execution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/MainExecution.lean#L67-L231
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/MainExecution.lean#L67-L231

import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
import Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.currentExecution (input : MethodInput d)
    (hp : 1 < input.p) (heps : 0 < input.eps) (hM0 : 0 < input.M0)
    (inst : PositiveInstance input.p d input.x0)
    (hsec : SecantInitialization input inst.oracle)
    (hM0L : input.M0 ≤ inst.L)
    (rateCoefficient : ℝ) (hrate : 1 ≤ rateCoefficient)
    (hanchorCoefficient : 1 + O3.anchorLogConstant ≤ rateCoefficient)
    (hlocal : ∀ data : RuntimeData d, data.input = input →
      runtimeCoefficient data * selectedAmort data.input.p data.hp ≤ rateCoefficient) :
    ∃ run : PairRunResult d,
      Executes (currentMethod d) input inst.oracle run ∧
      TraceExact inst.oracle run.trace ∧
      run.trace ≠ [] ∧
      run.trace.head?.map O3.Observation.point = some input.x0 ∧
      run.returnedWasQueried ∧
      lpNorm (conjugateExponent input.p)
        (inst.oracle.gradient run.returned) ≤ input.eps ∧
      (run.postInitializationCallCount : ℝ) ≤
        rateCoefficient * conditionBar inst input.eps ^ localCostExponent input.p +
        rateCoefficient * Real.log (Real.exp 1 + inst.L / input.M0) := by sorry
