-- Prove2me | Theorems.hex_c2.hex_d0.Thm_PositivityTheory_HtPt_Kftwo_Biq_numberField
-- name    : PositivityTheory.HtPt.Kftwo.Biq.numberField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:12.892831+00:00
-- url     : https://prove2.me/theorems/c2d05d2d-bfad-457e-99c4-f6e26179b77e
-- title:
--   Biq: number Field
-- statement:
--   The Biq construction uses the number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L209-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L209-L220

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
include B

theorem PositivityTheory.HtPt.Kftwo.Biq.numberField : NumberField F := by sorry
