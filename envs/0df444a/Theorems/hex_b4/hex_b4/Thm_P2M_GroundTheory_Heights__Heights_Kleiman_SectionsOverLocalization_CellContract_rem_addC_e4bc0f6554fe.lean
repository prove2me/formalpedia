-- Prove2me | Theorems.hex_b4.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_addC_e4bc0f6554fe
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_addC_e4bc0f6554fe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:33:08.290031+00:00
-- url     : https://prove2.me/theorems/b4b4434c-2bd9-559b-a55f-d293184c627a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem add C e4bc0f6554fe: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem add C e4bc0f6554fe construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract rem add C e4bc0f6554fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L151-L154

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_addC_e4bc0f6554fe {c : ∀ k, ι k} {I : ∀ k, Finset (ι k)} {k : K} (h : c k ∉ I k) :
    rem (addC c I k) ⟨k, c k⟩ = I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«rem_addC» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_addC_e4bc0f6554fe
