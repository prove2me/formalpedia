-- Prove2me | Theorems.hex_bc.hex_e5.Thm_PersuasionStopping_lemma_1
-- name    : PersuasionStopping.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:00.012062+00:00
-- url     : https://prove2.me/theorems/bce500ba-86d8-5915-98b6-861599a10d39
-- title:
--   Lemma 1 — strong duality sup_f inf_Λ L = min_Λ sup_f L, attained on both sides
-- statement:
--   Under Assumptions 1 and 2, $\sup_{f\in\Delta_{\mu_0}}\inf_{\Lambda\in B(T^\circ)}L(f,\Lambda)=\inf_{\Lambda\in B(T^\circ)}\sup_{f\in\Delta_{\mu_0}}L(f,\Lambda)$; the infimum on the right is attained by some $\Lambda^*\in B(T^\circ)$ and the supremum on the left by some $f^*\in\Delta_{\mu_0}$.
--
--   Differences from the source:
--   - reading: sup_f min_Λ L(f,Λ) → sup_f inf_Λ L(f,Λ); reason: the inner minimum is not attained (it is −∞) for f violating (OC-C)
--   - encoding: sup_f min_Λ L and min_Λ sup_f L → iSup / iInf of L in EReal over f ∈ Δ_{μ0} and Λ ∈ B(T°); reason: the inner infimum is −∞ for f violating (OC-C); EReal has no default values
--   - reading: B(T°) = positive Borel measures on T° → finite positive Borel measures on ℝ with no mass outside [0, Tbar); reason: Λ(t) = Λ([0,t)) is used as a real cumulative function throughout (pp. 7, 37, 47)
--   - reading: compact time space T, "a continuous interval throughout the body" → T = [0, Tbar] with Tbar > 0; reason: the body's convention (Section 4 writes T = [0, T̄]); the continuum is kept, finite T is not used
--   - encoding: U and V indirect utilities (no measurability stated) → U and V Borel measurable (Model.Standing); reason: makes ∫ V df and ∫ U df Lebesgue integrals; excludes no case in which the paper's integrals are defined
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Lemma 1, p. 7

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Lemma 1** (Strong duality; arXiv:2406.12278v4, Lemma 1, p. 7). Under Assumptions 1 and 2,
strong duality holds: `sup_f min_Λ L(f, Λ) = min_Λ sup_f L(f, Λ)` (D). Furthermore, the minimum is
achieved by some `Λ* ∈ B(T°)` and the supremum by some `f* ∈ Δ_{μ0}`. -/
theorem lemma_1 {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h1 : M.Assumption1) (h2 : M.Assumption2) :
    M.primalValueD = M.dualValueD ∧ (∃ Λ : Measure ℝ, M.DualOptD Λ) ∧
      ∃ f : Measure ((Θ → ℝ) × ℝ), M.PrimalOptD f := by sorry

end PersuasionStopping
