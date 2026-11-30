-- Prove2me | Theorems.hex_5b.hex_0f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_sum__5d2067aecfe5
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_sum__5d2067aecfe5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:07:45.647013+00:00
-- url     : https://prove2.me/theorems/5b0f2ead-d6dd-5f8f-bd73-dac32cccc799
-- title:
--   P2 M Global Theory Companion Theory Ar Num ar Num sum  5d2067aecfe5: P2 M Global Theory Companion Theory Ar Num ar Num sum  5d2067aecfe5
-- statement:
--   The P2 M Global Theory Companion Theory Ar Num ar Num sum  5d2067aecfe5 construction uses the P2 M Global Theory Companion Theory Ar Num ar Num sum  5d2067aecfe5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/MassFormulaConjugationAction.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/MassFormulaConjugationAction.lean#L47-L52

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_ba.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardCount
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MassFormulaConjugationAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
variable {K : Type} [Fintype K] {ι : K → Type} {σ : Type}
  (I : Ideal (MvPolynomial (Σ k, ι k) ℤ) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
  (P : Ideal (MvPolynomial (Σ k, ι k) ℤ)) (A : σ → HermLine ι)

theorem P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_sum__5d2067aecfe5 {α : Type} (s : Finset α) (H : α → MvPolynomial σ ℝ) :
    arNum I P A (∑ a ∈ s, H a) = ∑ a ∈ s, arNum I P A (H a) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Num».«arNum_sum'» := P2M_GlobalTheory_CompanionTheory_Ar_Num_arNum_sum__5d2067aecfe5
