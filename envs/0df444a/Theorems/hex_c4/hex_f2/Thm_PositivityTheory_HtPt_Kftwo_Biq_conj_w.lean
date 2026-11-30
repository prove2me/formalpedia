-- Prove2me | Theorems.hex_c4.hex_f2.Thm_PositivityTheory_HtPt_Kftwo_Biq_conj_w
-- name    : PositivityTheory.HtPt.Kftwo.Biq.conj_w
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:25:57.520933+00:00
-- url     : https://prove2.me/theorems/c4f22ff8-97da-4648-b024-955460704d72
-- title:
--   Biq: conj w
-- statement:
--   The Biq construction uses the conj w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L222-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L222-L235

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

theorem PositivityTheory.HtPt.Kftwo.Biq.conj_w (hm : 0 < m) (φ : F →+* ℂ) : starRingEnd ℂ (φ B.w) = 1 - φ B.w := by sorry
