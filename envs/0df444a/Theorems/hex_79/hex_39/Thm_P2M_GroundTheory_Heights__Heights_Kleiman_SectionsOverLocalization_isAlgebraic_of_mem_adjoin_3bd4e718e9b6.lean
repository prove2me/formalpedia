-- Prove2me | Theorems.hex_79.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_adjoin_3bd4e718e9b6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_adjoin_3bd4e718e9b6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:22:34.599846+00:00
-- url     : https://prove2.me/theorems/7939ed4a-e8f7-4c15-b93f-accf1342f4c0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of mem adjoin 3bd4e718e9b6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of m
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of mem adjoin 3bd4e718e9b6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of mem adjoin 3bd4e718e9b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L32-L38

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
variable {F : Type} [Field F] {B : Type} [CommRing B] [IsDomain B] [Algebra F B]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_adjoin_3bd4e718e9b6 (S : Subalgebra F B) {s : Set B} (hs : ∀ b ∈ s, IsAlgebraic S b)
    {b : B} (hb : b ∈ Algebra.adjoin F s) : IsAlgebraic S b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isAlgebraic_of_mem_adjoin» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_adjoin_3bd4e718e9b6
