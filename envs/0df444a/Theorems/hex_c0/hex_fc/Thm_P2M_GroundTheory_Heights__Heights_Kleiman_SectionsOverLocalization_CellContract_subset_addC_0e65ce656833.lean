-- Prove2me | Theorems.hex_c0.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_subset_addC_0e65ce656833
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_subset_addC_0e65ce656833
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:41.428971+00:00
-- url     : https://prove2.me/theorems/c0fc9847-79ea-5fda-85ff-c574d008b300
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract subset add C 0e65ce656833: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract sub
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract subset add C 0e65ce656833 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract subset add C 0e65ce656833 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L145-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L145-L148

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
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
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_subset_addC_0e65ce656833 (c : ∀ k, ι k) (I : ∀ k, Finset (ι k)) (k l : K) : I l ⊆ addC c I k l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«subset_addC» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_subset_addC_0e65ce656833
