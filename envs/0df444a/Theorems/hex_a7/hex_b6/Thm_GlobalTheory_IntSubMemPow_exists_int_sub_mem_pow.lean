-- Prove2me | Theorems.hex_a7.hex_b6.Thm_GlobalTheory_IntSubMemPow_exists_int_sub_mem_pow
-- name    : GlobalTheory.IntSubMemPow.exists_int_sub_mem_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:42.175803+00:00
-- url     : https://prove2.me/theorems/a7b63bdc-6d75-5113-8253-6b4b8edf8160
-- title:
--   Int Sub Mem Pow: exists int sub mem pow
-- statement:
--   The Int Sub Mem Pow construction uses the exists int sub mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntSubMemPow.lean#L75-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntSubMemPow.lean#L75-L104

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

theorem GlobalTheory.IntSubMemPow.exists_int_sub_mem_pow {E : Type} [Field E] [NumberField E] {p : ℕ} (hp : Nat.Prime p)
    (P : Ideal (NumberField.RingOfIntegers E)) (hP : Ideal.IsMaximal P)
    (hpP : (p : NumberField.RingOfIntegers E) ∈ P) (hN : Ideal.absNorm P = p)
    (hp2 : (p : NumberField.RingOfIntegers E) ∉ P ^ (2 : ℕ)) (k : ℕ)
    (a : NumberField.RingOfIntegers E) :
    ∃ m : ℤ, a - (m : NumberField.RingOfIntegers E) ∈ P ^ k := by sorry
