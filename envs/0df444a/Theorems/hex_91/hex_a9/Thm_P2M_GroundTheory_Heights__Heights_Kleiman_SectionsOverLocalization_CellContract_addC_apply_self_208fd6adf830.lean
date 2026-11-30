-- Prove2me | Theorems.hex_91.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_self_208fd6adf830
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_self_208fd6adf830
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:02:47.464772+00:00
-- url     : https://prove2.me/theorems/91a97147-0055-5c5c-aad7-fd8bb156943a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract add C apply self 208fd6adf830: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract add C apply self 208fd6adf830 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract add C apply self 208fd6adf830 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L137-L138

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_self_208fd6adf830 (c : ∀ k, ι k) (I : ∀ k, Finset (ι k)) (k : K) : addC c I k k = insert (c k) (I k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«addC_apply_self» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_self_208fd6adf830
