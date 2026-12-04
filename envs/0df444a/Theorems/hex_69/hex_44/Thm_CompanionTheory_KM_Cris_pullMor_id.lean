-- Prove2me | Theorems.hex_69.hex_44.Thm_CompanionTheory_KM_Cris_pullMor_id
-- name    : CompanionTheory.KM.Cris.pullMor_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:18:26.25363+00:00
-- url     : https://prove2.me/theorems/694451f0-bdbf-5aa9-b3b3-6302e1c541ab
-- title:
--   Cris: pull Mor id
-- statement:
--   The Cris construction uses the pull Mor id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/PullDSchMapId.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/PullDSchMapId.lean#L28-L33

import Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
import Definitions.hex_2d.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_PullDSchMapId
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison GlobalTheory.LogCris DividedPowers
open CompanionTheory CompanionTheory.KM CompanionTheory.KM.Cris
variable (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O] (ρ : O →+* k)

theorem CompanionTheory.KM.Cris.pullMor_id (F : B.Fn O) (m j : ℕ) (x : CH.H (Wc.OM l F ρ m) j) : (Wc.pullMor l ρ (mapId F) m).pull j x = x := by sorry
