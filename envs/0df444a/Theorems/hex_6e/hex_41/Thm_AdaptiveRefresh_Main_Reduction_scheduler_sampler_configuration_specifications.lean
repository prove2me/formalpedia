-- Prove2me | Theorems.hex_6e.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_configuration_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_configuration_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T23:04:59.535339+00:00
-- url     : https://prove2.me/theorems/6e4174c0-9b49-5030-9ba6-62784cbc2197
-- title:
--   Execution equivalence for fixed and register-configured additive samplers
-- statement:
--   Supplying the same coefficient preserves the complete execution and the locations of yields. The two configuration registers are reserved for that purpose.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_15.hex_67.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerConfiguration

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_configuration_specifications :
  (∀ (s : ArithmeticState) (K bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (hb : s.rr 2 = (bits : ℝ)),
    let t := (arithmeticStep (samplingStrengthCode K))^[4] s
    t.pc = 4 ∧ t.halted = false ∧ t.rr 62 = (10000*(K*bits^2) : ℕ) ∧ t.rr 63 = 0 ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (r : ℕ) (x : ℝ) (s : InteractionState)
    (unused : ∀ op, P[s.machine.pc]? = some op → r ∉ realOperands op),
    onlineStep P n m b T η G dec S ω (supplyRealParameter r x s) =
      supplyRealParameter r x (onlineStep P n m b T η G dec S ω s)) ∧
  (∀ (K : ℕ),
    (sampledRefreshProgram K)[126]? = some (.core (.realConst 61 ((10000*K : ℕ) : ℚ))) ∧
    (sampledRefreshProgram K)[316]? = some (.core (.realConst 144 ((10000*K : ℕ) : ℚ)))) ∧
  (∀ (K : ℕ),
    ((sampledRefreshProgram 0).set 126 (.core (.realConst 61 ((10000*K : ℕ) : ℚ)))).set 316
      (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) = sampledRefreshProgram K) ∧
  (∀ (K coefficient zero n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (scale : s.machine.rr coefficient = (10000*K : ℕ)) (hzero : s.machine.rr zero = 0),
    onlineStep (configurableAdditiveProgram coefficient zero) n m b T η G dec S ω s =
      onlineStep (sampledRefreshProgram K) n m b T η G dec S ω s) ∧
  (∀ (K n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ),
    let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
    let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
    let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
    configured^[ticks] (supply s) = supply (sampled^[ticks] s)) ∧
  (∀ (strength pc : ℕ),
    (configurableAdditiveProgram 2000 2001)[pc]? = some .yield ↔ (sampledRefreshProgram strength)[pc]? = some .yield) := by sorry

end AdaptiveRefresh.Main.Reduction
