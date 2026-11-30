-- Prove2me | Theorems.hex_bf.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_ea6d7f7ad91c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_ea6d7f7ad91c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:45.542659+00:00
-- url     : https://prove2.me/theorems/bf1410aa-d11b-4fa6-9d7e-152e92abbac4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one Block ea6d7f7ad91c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one Bloc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one Block ea6d7f7ad91c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over one Block ea6d7f7ad91c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L108-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L108-L120

import Mathlib
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_2d.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPositive
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver secOver secMOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_ea6d7f7ad91c (x : Fin (N + 1) → Ω) :
    mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) = Kleiman.primeOfOne (S := F) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mIdealOver_oneBlock» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_oneBlock_ea6d7f7ad91c
