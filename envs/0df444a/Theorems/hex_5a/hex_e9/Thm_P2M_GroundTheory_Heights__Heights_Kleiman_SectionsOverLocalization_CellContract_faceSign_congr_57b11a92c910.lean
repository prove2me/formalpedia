-- Prove2me | Theorems.hex_5a.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_congr_57b11a92c910
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_congr_57b11a92c910
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:31:47.15923+00:00
-- url     : https://prove2.me/theorems/5ae9560f-1416-5dd5-8166-c90a1d64ad51
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract face Sign congr 57b11a92c910: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract face Sign congr 57b11a92c910 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract face Sign congr 57b11a92c910 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L124-L128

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_congr_57b11a92c910 {I I' : ∀ k, Finset (ι k)} {l : K} (i : ι l) (hl : I l = I' l)
    (hc : ∀ m, (I m).card = (I' m).card) : faceSign I l i = faceSign I' l i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«faceSign_congr» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_congr_57b11a92c910
