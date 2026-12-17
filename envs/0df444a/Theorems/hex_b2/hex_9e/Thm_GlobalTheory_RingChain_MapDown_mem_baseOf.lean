-- Prove2me | Theorems.hex_b2.hex_9e.Thm_GlobalTheory_RingChain_MapDown_mem_baseOf
-- name    : GlobalTheory.RingChain.MapDown.mem_baseOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:00:41.527321+00:00
-- url     : https://prove2.me/theorems/b29ea5e3-d443-57b1-926c-841ed3b037fa
-- title:
--   Map Down: mem base Of
-- statement:
--   The Map Down construction uses the mem base Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L36-L40

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MapDown
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {h : ℕ}

theorem GlobalTheory.RingChain.MapDown.mem_baseOf (π : A) (x : Fin h → A) : x ∈ baseOf π h ↔ ∀ i, π ∣ x i := by sorry
