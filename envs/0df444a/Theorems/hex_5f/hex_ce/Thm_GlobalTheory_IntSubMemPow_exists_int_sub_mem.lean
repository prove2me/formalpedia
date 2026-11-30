-- Prove2me | Theorems.hex_5f.hex_ce.Thm_GlobalTheory_IntSubMemPow_exists_int_sub_mem
-- name    : GlobalTheory.IntSubMemPow.exists_int_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:50.277129+00:00
-- url     : https://prove2.me/theorems/5fce8625-602c-4585-af6e-387b38d96dff
-- title:
--   Int Sub Mem Pow: exists int sub mem
-- statement:
--   The Int Sub Mem Pow construction uses the exists int sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntSubMemPow.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntSubMemPow.lean#L5-L23

import Mathlib
import Definitions.hex_fb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSubMemPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntSubMemPow

theorem GlobalTheory.IntSubMemPow.exists_int_sub_mem {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (P : Ideal R)
    (hP : P ≠ ⊤) (hc : Nat.card (R ⧸ P) = p) (a : R) : ∃ m : ℤ, a - (m : R) ∈ P := by sorry
