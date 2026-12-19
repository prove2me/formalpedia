-- Prove2me | Theorems.hex_99.hex_d6.Thm_InventoryExperimentBias_proposition_2
-- name    : InventoryExperimentBias.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:12.323683+00:00
-- url     : https://prove2.me/theorems/99d6fcf9-d4aa-5c21-8fd6-859ec557e571
-- title:
--   Proposition 2 — exact GTE formula and nonnegative sign
-- statement:
--   Under Scenario 1 and Assumptions 1 and 2, the GTE equals the average over items and periods of $\mathbb E R^+_{n,t}(\hat S_{n,t}(\mathbf 1),D_{n,t})-\mathbb E R^+_{n,t}(\hat S_{n,t}(\mathbf 0),D_{n,t})$. For thresholds and a common bound $\underline\Delta$ with the properties of Lemma 1, the GTE is nonnegative whenever $\underline\Delta<\Delta_0<\Delta_1\le0$.
--
--   Differences from the source:
--   - reading: the period-specific lower bounds Δ̃_t from Lemma 1 and Δ̲ = max_t Δ̃_t → any thresholds and common bound satisfying Lemma 1’s conclusion (negative, common bound is their maximum, slack-or-interior dichotomy on (Δ̲, 0]), taken as hypotheses; reason: Lemma 1 is an existence statement and the proofs (PDF pp. 30-33) use only its dichotomy on (Δ̃_t, 0]; the thresholds constructed in Appendix A.2 are an instance
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Proposition 2, p. 10

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

namespace InventoryExperimentBias

universe u

/-- Proposition 2: the exact `R⁺` GTE identity and its sign on Lemma 1's common interval. -/
theorem proposition_2 {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S)
    (threshold : Fin T → ℝ) (common : ℝ)
    (hthreshold : (∀ t, threshold t < 0) ∧ IsCommonLower threshold common ∧ common < 0 ∧
      ∀ t Delta, common < Delta → Delta ≤ 0 → StructuralCase S Delta t) :
    gte R = globalRplusContrast S ∧
      (common < S.Delta0 → S.Delta0 < S.Delta1 → S.Delta1 ≤ 0 → 0 ≤ gte R) := by sorry

end InventoryExperimentBias
