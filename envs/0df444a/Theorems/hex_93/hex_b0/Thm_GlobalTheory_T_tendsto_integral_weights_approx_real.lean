-- Prove2me | Theorems.hex_93.hex_b0.Thm_GlobalTheory_T_tendsto_integral_weights_approx_real
-- name    : GlobalTheory.T.tendsto_integral_weights_approx_real
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:49.998808+00:00
-- url     : https://prove2.me/theorems/93b0aee9-9bd9-4458-83af-954b6664f626
-- title:
--   T: tendsto integral weights approx real
-- statement:
--   The T construction uses the tendsto integral weights approx real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoIntegralWeightsApproxRealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoIntegralWeightsApproxRealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxReal
import Mathlib
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_62.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxRealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_integral_weights_approx_real : ∀ (ι : Type) [Fintype ι] (N : ℕ) (Φ : Pol ι N →ₗ[ℝ] ℝ) (d : ℕ) (lam : ι → Fin N → ℝ), ∃ (u : ℕ → ι → Fin N → ℤ) (c : ℕ → ℝ), (∀ m, 0 < c m) ∧ (∀ m τ (a b : Fin N), lam τ a ≤ lam τ b → u m τ a ≤ u m τ b) ∧ Tendsto (fun m => c m * Φ (linRoot (fun τ i => (u m τ i : ℝ)) ^ d)) atTop (𝓝 (Φ (linRoot lam ^ d))) := by sorry
