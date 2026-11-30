-- Prove2me | Theorems.hex_4d.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_C_2694661f30c1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_C_2694661f30c1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:39.332873+00:00
-- url     : https://prove2.me/theorems/4dbe64b3-9d6b-4d90-8838-75361fbab847
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map C 2694661f30c1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map C 2694661f30
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map C 2694661f30c1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map C 2694661f30c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L111-L113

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_C_2694661f30c1 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (a : chartRingOver F y c) :
    chartConeMap y c (MvPolynomial.C a) = MvPolynomial.C (a : Ω) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartConeMap_C» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_C_2694661f30c1
