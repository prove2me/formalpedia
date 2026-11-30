-- Prove2me | Theorems.hex_a1.hex_d0.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_i
-- name    : PositivityTheory.HtPt.Kftwo.Biq.integral_i
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:17.266802+00:00
-- url     : https://prove2.me/theorems/a1d09e79-9d09-41c9-bae8-513e90c0deca
-- title:
--   Biq: integral i
-- statement:
--   The Biq construction uses the integral i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L128-L129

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

theorem PositivityTheory.HtPt.Kftwo.Biq.integral_i : IsIntegral ℤ B.i := by sorry
