-- Prove2me | Theorems.hex_d2.hex_57.Thm_syracuse_primitive_word_residual_after_190537_anchored_double_swaps
-- name    : syracuse_primitive_word_residual_after_190537_anchored_double_swaps
-- status  : Open
-- author  : @studer
-- created : 2026-12-08T19:56:17.718265+00:00
-- url     : https://prove2.me/theorems/d257064e-70a7-5297-b4dc-f8fd2647784c
-- title:
--   Primitive Syracuse word residual after the anchored double swaps at period 190537
-- statement:
--   With every assumption of the preceding primitive-word residual, additionally exclude cyclic rotations of the lower mechanical word with the first pair and any disjoint interior adjacent pair swapped.
-- source:
--   Refines https://prove2.me/theorems/e78b9167-0664-5bc2-80cb-c4c3fa271702 using the anchored double-swap nondivisibility theorem.

import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_residual_after_190537_anchored_double_swaps (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hlength : 7621 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length)
    (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2887463 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤
        syracuseAffineConstant (w.rotate d))
    (hsparse : (w.length = 7621 ∧ w.sum = 12079) ∨ 8286 ≤ w.length)
    (hcandidate : 92011 * (50508 * w.length / 31867 + 1) < 145834 * w.length)
    (hadj : 99991 * (50508 * w.length / 31867 + 1) < 158482 * w.length)
    (htriple : 69866 * (50508 * w.length / 31867 + 1) < 110735 * w.length)
    (hlarge : 73297 * (50508 * w.length / 31867 + 1) < 116173 * w.length)
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 665*a + 10946*b ∧ w.sum = 1054*a + 17349*b ∧ 2*a < 15*b ∧ 10*b < 3*a)
    (hunbalanced : ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum)
    (hcoords247 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 15601*b ∧ w.sum = 50508*a + 24727*b)
    (hcoords1241 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 47468*b ∧ w.sum = 50508*a + 75235*b)
    (hcoords6148 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hnotAdjacentSwap : ¬ (∃ i d : ℕ, i < 190537 ∧
      let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
      let v :=
        if i = 190536 then (List.range' 1 190535).map e ++ [e 0, e 190536]
        else (List.range' 0 i).map e ++ [e (i+1), e i] ++
          (List.range' (i+2) (190537-(i+2))).map e
      w = v.rotate d))
    (hnotAnchoredDoubleSwap : ¬ (∃ i d : ℕ, 2 ≤ i ∧ i < 190536 ∧
      let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
      let v := [2,1] ++ (List.range' 2 (i-2)).map e ++ [e (i+1),e i] ++
        (List.range' (i+2) (190537-(i+2))).map e
      w = v.rotate d)) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
