-- Prove2me | Theorems.hex_6d.hex_fc.Thm_Prove2MeCutFamilyBSharpThreshold_sharp_threshold
-- name    : Prove2MeCutFamilyBSharpThreshold.sharp_threshold
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:31.322504+00:00
-- url     : https://prove2.me/theorems/6dfcad42-fb19-5d60-80fc-2b44593e674f
-- title:
--   Exact threshold and bounded counterexample below it
-- statement:
--   Let X be a set of even cuts at least four with least element x and Y a set of odd cuts at least five with least element y. For any actual Sprague–Grundy functions, the function for {1}∪X∪Y agrees with the function for {1,x} at every positive pile size if and only if 3x<y. If y<3x they differ at a positive size at most 4x. [Original source](https://arxiv.org/abs/2203.02457) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cut-family-b/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cut-family-b/README.md)
-- source:
--   Ellis–Thanatipanonda, §7 Conjecture 2, sharp converse and formalization, https://arxiv.org/abs/2203.02457

import Definitions.hex_d3.hex_d3.Def_Prove2MeCutFamilyBSharpThreshold

open Prove2MeCutFamilyBSharpThreshold

open scoped BigOperators

theorem Prove2MeCutFamilyBSharpThreshold.sharp_threshold (X Y : Set ℕ) (x y : ℕ) (hx : IsLeast X x) (hy : IsLeast Y y)
    (hX : ∀ z ∈ X, 4 ≤ z ∧ Even z) (hY : ∀ z ∈ Y, 5 ≤ z ∧ Odd z)
    (f g : ℕ → ℕ) (hf : SpragueGrundy ({1} ∪ X ∪ Y) f)
    (hg : SpragueGrundy {1,x} g) :
    ((∀ n : ℕ, 1 ≤ n → f n=g n) ↔ 3*x < y) ∧
    (y < 3*x → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4*x ∧ f n≠g n) := by sorry
