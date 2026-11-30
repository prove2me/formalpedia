-- Prove2me | Theorems.hex_87.hex_8c.Thm_PositivityTheory_HtPt_Kftwo_Biq_mem_real
-- name    : PositivityTheory.HtPt.Kftwo.Biq.mem_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:25:38.255899+00:00
-- url     : https://prove2.me/theorems/878c4674-03e2-5889-8170-1d21be69938d
-- title:
--   Biq: mem real
-- statement:
--   The Biq construction uses the mem real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L249-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L249-L252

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

theorem PositivityTheory.HtPt.Kftwo.Biq.mem_real (hm : 0 < m) {x : F} (h : B.σ (B.τ x) = x) : x ∈ maximalRealSubfield F := by sorry
