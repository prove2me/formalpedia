-- Prove2me | Theorems.hex_bc.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_oneBlock_comp_0fe3a075b255
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_oneBlock_comp_0fe3a075b255
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:02.87348+00:00
-- url     : https://prove2.me/theorems/bc89f945-f8a4-5b3f-b00a-546c26be9145
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts one Block comp 0fe3a075b255: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts one Block
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts one Block comp 0fe3a075b255 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts one Block comp 0fe3a075b255 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockComp.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockComp.lean#L38-L54

import Mathlib
import Definitions.hex_15.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastExtra
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_38.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneMemSecOverZero
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e6.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosed
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
import Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable (F)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_oneBlock_comp_0fe3a075b255 {κ κ' : Type} (σ : κ' ≃ κ) (v : κ → Ω) :
    IndefiniteRowSideFullHecke.Kleiman2.modelPts F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (v ∘ σ)) =
      IndefiniteRowSideFullHecke.Kleiman2.modelPts F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«modelPts_oneBlock_comp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_oneBlock_comp_0fe3a075b255
