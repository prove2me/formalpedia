-- Prove2me | Theorems.hex_c1.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_quotient_mIdealOver_c3180b9b5657
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_quotient_mIdealOver_c3180b9b5657
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:17:10.261117+00:00
-- url     : https://prove2.me/theorems/c104f113-b65e-5b77-97f7-e872fa27dcfa
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg quotient m Ideal Over c3180b9b5657: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg quotient m
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg quotient m Ideal Over c3180b9b5657 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg quotient m Ideal Over c3180b9b5657 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L136-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L136-L196

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K : Type} {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_quotient_mIdealOver_c3180b9b5657 [Fintype K] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    Algebra.trdeg F (MvPolynomial (Σ k, ι k) F ⧸ mIdealOver F y) =
      Algebra.trdeg F (chartRingOver F y c) + Fintype.card K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«trdeg_quotient_mIdealOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_quotient_mIdealOver_c3180b9b5657
