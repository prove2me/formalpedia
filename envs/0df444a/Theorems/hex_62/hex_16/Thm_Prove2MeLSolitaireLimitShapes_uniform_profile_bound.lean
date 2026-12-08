-- Prove2me | Theorems.hex_62.hex_16.Thm_Prove2MeLSolitaireLimitShapes_uniform_profile_bound
-- name    : Prove2MeLSolitaireLimitShapes.uniform_profile_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:47:23.736663+00:00
-- url     : https://prove2.me/theorems/6216c1f3-4831-5299-b6d4-a4196128b9f2
-- title:
--   Uniform profile comparison at every admissible large scale
-- statement:
--   For any positive deck size, any layer set containing one, any recurrent state of that mass and any largest-mass admissible stable reference, the absolute profile difference at x≥ε>0 is at most 4/(aε²)+√2/(ε√n), provided aε≥2. [Original source](https://combinatorialpress.com/article/ojac/vol15/192.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/l-solitaire-limit-shapes/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Solitaire/GeneralTheorem.lean)
-- source:
--   Eriksson–Jonsson–Sjöstrand, Conjecture 1 and Definitions 2–4, https://combinatorialpress.com/article/ojac/vol15/192.pdf

import Definitions.hex_72.hex_be.Def_Prove2MeLSolitaireLimitShapes

open Prove2MeLSolitaireLimitShapes

open scoped BigOperators

theorem Prove2MeLSolitaireLimitShapes.uniform_profile_bound (L : Set ℕ) (hL : 1 ∈ L) (n : ℕ) (hn : 0 < n)
    (ρ ζ : List ℕ) (hρ : Recurrent L n ρ) (hζ : StableReference L n ζ)
    (a ε x : ℝ) (ha : 0 < a) (he : 0 < ε) (hx : ε ≤ x) (hscale : 2 ≤ a*ε) :
    |profile a ρ x-profile a ζ x| ≤ 4/(a*ε^2)+Real.sqrt 2/(ε*Real.sqrt n) := by sorry
