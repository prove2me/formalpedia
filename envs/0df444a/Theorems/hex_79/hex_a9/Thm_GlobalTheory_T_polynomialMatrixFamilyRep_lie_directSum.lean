-- Prove2me | Theorems.hex_79.hex_a9.Thm_GlobalTheory_T_polynomialMatrixFamilyRep_lie_directSum
-- name    : GlobalTheory.T.polynomialMatrixFamilyRep_lie_directSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:15.637051+00:00
-- url     : https://prove2.me/theorems/79a9b6d7-45bd-5d4b-a167-966655b99867
-- title:
--   T: polynomial Matrix Family Rep lie direct Sum
-- statement:
--   The T construction uses the polynomial Matrix Family Rep lie direct Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialMatrixFamilyRepLieDirectSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialMatrixFamilyRepLieDirectSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieDirectSum
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieDirectSumStatement
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomialMatrixFamilyRep_lie_directSum : ∀ {ι : Type} [Fintype ι] {m : ι → ℕ} (ρ σ : PolyRep m) {R : Type} [CommRing R] (A : Mat m R), (ρ.sum σ).lie A = blockSum (ρ.lie A) (σ.lie A) := by sorry
