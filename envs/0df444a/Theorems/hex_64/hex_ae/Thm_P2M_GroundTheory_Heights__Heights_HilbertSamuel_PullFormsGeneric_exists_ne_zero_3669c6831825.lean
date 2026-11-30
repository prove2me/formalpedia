-- Prove2me | Theorems.hex_64.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_exists_ne_zero_3669c6831825
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_exists_ne_zero_3669c6831825
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:28.82648+00:00
-- url     : https://prove2.me/theorems/64ae65ae-a0ca-589b-bcf6-4d7c7141b230
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic exists ne zero 3669c6831825: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic exists ne zero 3669c6831825
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic exists ne zero 3669c6831825 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Forms Generic exists ne zero 3669c6831825 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFormsGeneric.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFormsGeneric.lean#L79-L89

import Mathlib
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_06.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullRatiosAlgebraic
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFormsGeneric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_exists_ne_zero_3669c6831825 {y : (Σ k, ι k) → Ω} {D : ℕ} {e : K → ℕ} {L : Fin (D + 1) → MRing ι}
    (hA : IsArithVar (mCoordIdeal y) (D + 1)) (hL : ∀ j, IsMultiHomog (L j) e)
    (hz : ∀ z ∈ mcPts (mCoordIdeal y), ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0) :
    ∃ j, aeval y (L j) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFormsGeneric».«exists_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_exists_ne_zero_3669c6831825
