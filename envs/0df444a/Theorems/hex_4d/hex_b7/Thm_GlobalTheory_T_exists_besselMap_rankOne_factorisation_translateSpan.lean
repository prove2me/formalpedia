-- Prove2me | Theorems.hex_4d.hex_b7.Thm_GlobalTheory_T_exists_besselMap_rankOne_factorisation_translateSpan
-- name    : GlobalTheory.T.exists_besselMap_rankOne_factorisation_translateSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:03:05.623033+00:00
-- url     : https://prove2.me/theorems/4db7c2b2-7bf2-5484-b09a-2d047d737141
-- title:
--   T: exists bessel Map rank One factorisation translate Span
-- statement:
--   The T construction uses the exists bessel Map rank One factorisation translate Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBesselMapRankOneFactorisationTranslateSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBesselMapRankOneFactorisationTranslateSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselMapRankOneFactorisationTranslateSpan
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselMapRankOneFactorisationTranslateSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_besselMap_rankOne_factorisation_translateSpan : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)) , Std σ w a μG d → Side z π μS → IsSmoothVec σ w → MultOne z (psiGen k r z c) σ π → ∀ ν : Measure (Mt k r), IsQuotMeas μG μS ν → NonVan z (psiGen k r z c) σ π w μG ν → ∃ l : H → Wp, IsEll z (psiGen k r z c) π μS σ (DD σ w) l := by sorry
