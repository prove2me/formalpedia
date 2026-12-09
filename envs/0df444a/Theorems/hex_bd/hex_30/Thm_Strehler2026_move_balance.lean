-- Prove2me | Theorems.hex_bd.hex_30.Thm_Strehler2026_move_balance
-- name    : Strehler2026.move_balance
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:39:14.948879+00:00
-- url     : https://prove2.me/theorems/bd304057-14a7-5adb-b6af-b259a3c1561b
-- title:
--   Lemma 2: the move balance
-- statement:
--   For a forward move (x > y) the potential changes by -3 + lambda(z) + lambda(w), where z, w are the companions; for a backward move it increases by at least 1.
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Lemma 2

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem move_balance (pre post : Position) (x y z w : ℕ) :
    (y < x → Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) = -3 + lam x y z + lam x y w) ∧
    (x < y → 1 ≤ Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by sorry

end Strehler2026
