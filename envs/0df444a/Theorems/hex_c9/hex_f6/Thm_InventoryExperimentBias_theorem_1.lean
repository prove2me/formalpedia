-- Prove2me | Theorems.hex_c9.hex_f6.Thm_InventoryExperimentBias_theorem_1
-- name    : InventoryExperimentBias.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:58.822689+00:00
-- url     : https://prove2.me/theorems/c9f6ac60-cd22-5af3-a807-dcef77272b8b
-- title:
--   Theorem 1 — switchback bias identity and nonpositive sign
-- statement:
--   Under Scenario 1 and Assumptions 1 and 2, switchback bias equals $-\frac1{NT}\sum_n\sum_{t\le T-1}c_n(\mathbb E(\hat S_{n,t}(\mathbf 1)-D_{n,t})^+-\mathbb E(\hat S_{n,t}(\mathbf 0)-D_{n,t})^+)$. For period thresholds $\widetilde\Delta_t$ and common bound $\underline\Delta$ with the properties of Lemma 1 that satisfy $\theta_t\widetilde\Delta_t+\kappa_t\le0$ for every $t$, with $\theta_t,\kappa_t$ from Equation (17), the switchback bias is nonpositive whenever $\underline\Delta<\Delta_0<\Delta_1\le0$.
--
--   Differences from the source:
--   - reading: the period-specific lower bounds Δ̃_t from Lemma 1 and Δ̲ = max_t Δ̃_t → any thresholds and common bound satisfying Lemma 1’s conclusion (negative, common bound is their maximum, slack-or-interior dichotomy on (Δ̲, 0]), taken as hypotheses; reason: Lemma 1 is an existence statement and the proofs (PDF pp. 30-33) use only its dichotomy on (Δ̃_t, 0]; the thresholds constructed in Appendix A.2 are an instance
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Theorem 1, pp. 10-11

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

namespace InventoryExperimentBias

universe u

/-- Theorem 1: the exact SW leftover identity and the equation (4) sufficient condition for
nonpositive bias throughout the common interval. -/
theorem theorem_1 {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R) (E : Experiment N T)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S)
    (threshold : Fin T → ℝ) (common : ℝ)
    (hthreshold : (∀ t, threshold t < 0) ∧ IsCommonLower threshold common ∧ common < 0 ∧
      ∀ t Delta, common < Delta → Delta ≤ 0 → StructuralCase S Delta t)
    (hEq4 : ∀ t, theta S t * threshold t + kappa S t ≤ 0) :
    designBias E R (swWeight N T E.p) = swBiasFormula S ∧
      (common < S.Delta0 → S.Delta0 < S.Delta1 → S.Delta1 ≤ 0 →
        designBias E R (swWeight N T E.p) ≤ 0) := by sorry

end InventoryExperimentBias
