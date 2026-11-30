-- Prove2me | Theorems.hex_89.hex_a3.Thm_P2M_PositivityTheory_HtPt_Kftwo_Biq__O_J_d0b085fd53ae
-- name    : P2M_PositivityTheory_HtPt_Kftwo_Biq__O_J_d0b085fd53ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:38.272181+00:00
-- url     : https://prove2.me/theorems/89a336ff-a050-514a-a135-1cc0926d1caa
-- title:
--   P2 M Positivity Theory Ht Pt Kftwo Biq  O J d0b085fd53ae: P2 M Positivity Theory Ht Pt Kftwo Biq  O J d0b085fd53ae
-- statement:
--   The P2 M Positivity Theory Ht Pt Kftwo Biq  O J d0b085fd53ae construction uses the P2 M Positivity Theory Ht Pt Kftwo Biq  O J d0b085fd53ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHost.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHost.lean#L59-L59

import Mathlib
import Definitions.hex_0b.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDefs
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_59.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [NumberField F] {m : ℕ} (B : Biq F m)

theorem P2M_PositivityTheory_HtPt_Kftwo_Biq__O_J_d0b085fd53ae : B.σO B.J = -B.J := by sorry

alias «PositivityTheory».«HtPt».«Kftwo».«Biq».«σO_J» := P2M_PositivityTheory_HtPt_Kftwo_Biq__O_J_d0b085fd53ae
