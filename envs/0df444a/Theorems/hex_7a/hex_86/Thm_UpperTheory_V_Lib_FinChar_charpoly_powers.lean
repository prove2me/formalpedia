-- Prove2me | Theorems.hex_7a.hex_86.Thm_UpperTheory_V_Lib_FinChar_charpoly_powers
-- name    : UpperTheory.V.Lib.FinChar.charpoly_powers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:49.574507+00:00
-- url     : https://prove2.me/theorems/7a867051-7e0a-4d0f-a813-34dab68d67b7
-- title:
--   Fin Char: charpoly powers
-- statement:
--   The Fin Char construction uses the charpoly powers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FinChar.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FinChar.lean#L40-L60

import Mathlib
import Definitions.hex_ba.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FinChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.FinChar
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

theorem UpperTheory.V.Lib.FinChar.charpoly_powers (T : (Matrix (Fin n) (Fin n) k)ˣ) {m : ℕ} (hm : 0 < m) (hT : T ^ m = 1) :
    ∃ d : Fin n → k, (∀ i, d i ^ m = 1) ∧ ∀ a : ℕ, (T ^ a).val.charpoly = ∏ i, (X - C (d i ^ a)) := by sorry
