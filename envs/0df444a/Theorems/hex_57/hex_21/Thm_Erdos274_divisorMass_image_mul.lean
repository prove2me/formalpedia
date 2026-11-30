-- Prove2me | Theorems.hex_57.hex_21.Thm_Erdos274_divisorMass_image_mul
-- name    : Erdos274.divisorMass_image_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:44.131881+00:00
-- url     : https://prove2.me/theorems/57211d1c-78ac-5612-b9bf-aa9172c8366b
-- title:
--   Erdos274: divisor Mass image mul
-- statement:
--   **The scaling identity** `μ(kR) = k·μ(R)` for a finite family of nonzero
--   sizes (Sun 2004, Lemma 3.1).
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L235-L238
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L235-L238

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisorMass_image_mul {k : ℕ} (hk : k ≠ 0) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r ≠ 0) :
    divisorMass (R.image (k * ·)) = k * divisorMass R := by sorry
