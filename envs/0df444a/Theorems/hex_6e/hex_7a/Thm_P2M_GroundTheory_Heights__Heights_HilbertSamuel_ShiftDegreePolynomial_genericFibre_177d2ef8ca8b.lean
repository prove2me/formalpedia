-- Prove2me | Theorems.hex_6e.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_genericFibre_177d2ef8ca8b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_genericFibre_177d2ef8ca8b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:42.935916+00:00
-- url     : https://prove2.me/theorems/6e7a25f9-76d5-4df3-b921-f6921ad9d494
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial generic Fibre 177d2ef8ca8b: P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial generic Fibre 177d2ef8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial generic Fibre 177d2ef8ca8b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Degree Polynomial generic Fibre 177d2ef8ca8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftDegreePolynomial.lean#L48-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftDegreePolynomial.lean#L48-L79

import Mathlib
import Definitions.hex_a2.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftDegreePolynomial
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ShiftDegreePolynomial

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_genericFibre_177d2ef8ca8b {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {D : ℕ} (hP : IsArithVar P (D + 1)) :
    GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiProjPrime (P.map (MvPolynomial.map (Int.castRingHom ℚ))) ∧
      ringKrullDim (MvPolynomial (Σ k, ι k) ℚ ⧸ P.map (MvPolynomial.map (Int.castRingHom ℚ))) =
        ((D + Fintype.card K : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ShiftDegreePolynomial».«genericFibre» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_genericFibre_177d2ef8ca8b
