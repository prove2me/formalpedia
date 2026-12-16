-- Prove2me | Theorems.hex_a5.hex_ce.Thm_AdaptiveRefresh_Main_Reduction_scheduler_parameter_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_parameter_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T23:09:30.984623+00:00
-- url     : https://prove2.me/theorems/a5ce5c84-7cae-5bde-a34c-304b03e82a04
-- title:
--   Parameter selection and decomposition costs for the expander scheduler
-- statement:
--   The parameters fit the decomposition promise and yield valid child accuracies. They bound inverse accuracy, the number of needed contexts, and the cost of the decomposer.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private capacityLogFactor additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_parameter_specifications :
  (∀ (C K m : ℕ) (ε : ℝ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false)
    (hBits : s.rr 2 = capacityBits (max 2 m)) (hε : s.rr 0 = ε),
    let t := (arithmeticStep (schedulerParametersCode C K))^[13] s
    t.pc = 13 ∧ t.halted = false ∧
      t.rr 6 = schedulerConductance K m ∧
      t.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.nm = s.nm ∧ t.rm = s.rm) ∧
  (∀ {K : ℝ} (hK : 0 < K) (m : ℕ),
    0 < schedulerConductance K m ∧ schedulerConductance K m ≤ (K * logCapacity m ^ 4)⁻¹) ∧
  (∀ {C φ ε : ℝ} (hC : 1 ≤ C) (hφ : 0 < φ) (hφ₁ : φ ≤ 1)
    (hε : 0 < ε) (hε₂ : ε < 1 / 2),
    0 < schedulerAccuracy C φ ε ∧ schedulerAccuracy C φ ε < 1 / 2) ∧
  (∀ {K : ℝ} (hK : 0 < K) {n m : ℕ} (hn : n ≤ m),
    let L := logCapacity m
    let A := K * capacityLogFactor ^ 4
    let φ := schedulerConductance K m
    φ⁻¹ * logCapacity n ^ 5 ≤ A * L ^ 9 ∧
      φ⁻¹ ^ 3 * logCapacity n ^ 7 ≤ A ^ 3 * L ^ 19) ∧
  (∀ {P : OnlineProgram} {C K : ℝ}
    {n m T : ℕ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hC : 0 ≤ C) (hK : 0 < K) (hn : n ≤ m)
    (h : SuccessfulDecomposition P C (schedulerConductance K m) n m T G S ω),
    ∃ k : ℕ,
      let φ := schedulerConductance K m
      let state := interaction P n m 0 T φ G false S ω k
      let A := K * capacityLogFactor ^ 4
      let L := logCapacity m
      (state.done = true ∨ ¬ UnweightedInput state.G) ∧
      ∃ first rest, state.outputs = first :: rest ∧
        ValidDecompositionTrace C φ n m [] state.outputs ∧
        (first.work : ℝ) ≤ C * (n + m + 1) * A * L ^ 9 ∧
        (first.H.length : ℝ) ≤ C * (n + m + 1) * A * L ^ 9 ∧
        ∀ (j : ℕ) (o : Snapshot), state.outputs[j]? = some o →
          (o.work : ℝ) - first.work ≤ C * (j + 1) * A ^ 3 * L ^ 19 ∧
          (((rest.take j).map fun frame => frame.H.length).sum : ℝ) ≤
            C * (j + 1) * A ^ 3 * L ^ 19) ∧
  (∀ (Q : ℝ) (h : ℕ),
    ∃ d : ℕ, ∀ {n m T k : ℕ}, 2 ≤ m → n ≤ m → T ≤ (n + m + 2) ^ h →
      (k : ℝ) ≤ Q * (n + m + T + 1) * logCapacity m ^ 19 →
      k + 1 ≤ m ^ d) ∧
  (∀ {C C' φ : ℝ} {n m : ℕ}
    {G : Graph} {pieces : List ExpanderPiece} (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : ValidDecomposition C φ n m G pieces),
    ValidDecomposition C' φ n m G pieces) ∧
  (∀ {C C' φ : ℝ} {n m : ℕ}
    {pieces : List ExpanderPiece} {frames : List Snapshot}
    (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : ValidDecompositionTrace C φ n m pieces frames),
    ValidDecompositionTrace C' φ n m pieces frames) ∧
  (∀ {P : OnlineProgram} {C C' φ : ℝ}
    {n m T : ℕ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : SuccessfulDecomposition P C φ n m T G S ω),
    SuccessfulDecomposition P C' φ n m T G S ω) ∧
  (∀ (h58 : bernsteinTheorem58) (h : ℕ) (c : ℝ) (hc : 0 < c),
    ∃ (decomposer : OnlineProgram) (C K : ℕ), 1 ≤ C ∧ 1 ≤ K ∧
      ∀ (n m T : ℕ) (G : Graph) (S : Strategy),
        ValidGraph n G → G.length ≤ m → UnweightedInput G →
        T ≤ (n+m+2)^h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G S ω}) ∧
  (∀ {C K ε : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (m : ℕ),
    (schedulerAccuracy C (schedulerConductance K m) ε)⁻¹ ≤
      additiveScaleConstant C K * logCapacity m ^ 20 * ε⁻¹) := by sorry

end AdaptiveRefresh.Main.Reduction
