-- Prove2me | Theorems.hex_7e.hex_1b.Thm_PositivityTheory_HtPt_Kftwo_Biq_int_of_integral
-- name    : PositivityTheory.HtPt.Kftwo.Biq.int_of_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:08.506269+00:00
-- url     : https://prove2.me/theorems/7e1b4461-2760-43fe-a8ad-35313527fe2f
-- title:
--   Biq: int of integral
-- statement:
--   The Biq construction uses the int of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L109-L112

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

theorem PositivityTheory.HtPt.Kftwo.Biq.int_of_integral {q : ℚ} (h : IsIntegral ℤ (q : F)) : ∃ n : ℤ, q = n := by sorry
