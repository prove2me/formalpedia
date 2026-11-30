-- Prove2me | Theorems.hex_5b.hex_3d.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_int
-- name    : PositivityTheory.HtPt.Kftwo.Biq.integral_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:25:56.227969+00:00
-- url     : https://prove2.me/theorems/5b3d456f-c6ac-4f55-9af0-b377fb1b2370
-- title:
--   Biq: integral int
-- statement:
--   The Biq construction uses the integral int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L121-L122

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
omit [CharZero F]

theorem PositivityTheory.HtPt.Kftwo.Biq.integral_int (n : ℤ) : IsIntegral ℤ (n : F) := by sorry
