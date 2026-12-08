-- Prove2me | Theorems.hex_aa.hex_b1.Thm_HKOT23_FiniteSampler_word_displacement_comparison
-- name    : HKOT23.FiniteSampler.word_displacement_comparison
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:09:29.620824+00:00
-- url     : https://prove2.me/theorems/aab19550-0cdf-5f7d-a93b-95eedff69b9b
-- title:
--   Displacement comparison for short isometric gate words
-- statement:
--   Consider a finite set of linear isometries, a vector x, and an ensemble of isometries whose mean action on x is zero. Suppose each ensemble element acts on x within epsilon of a gate word of length at most L. If each gate moves x by at most D, then the norm of x is at most epsilon plus LD.
-- source:
--   Path comparison for local random unitary walks, supporting the finite basis ensemble used in https://arxiv.org/abs/2302.14066, Appendix C.

import Mathlib

set_option autoImplicit false
set_option linter.all false


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem HKOT23.FiniteSampler.word_displacement_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι] (gates : Finset (E →ₗᵢ[ℂ] E))
    (x : E) (weight : ι → ℝ) (u : ι → E →ₗᵢ[ℂ] E)
    (D ε : ℝ) (L : ℕ) (hD : 0 ≤ D)
    (hw : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (hzero : ∑ i, (weight i:ℂ) • u i x = 0)
    (happrox : ∀ i, ∃ word : List (E →ₗᵢ[ℂ] E),
      word.length ≤ L ∧ (∀ g ∈ word, g ∈ gates) ∧ ‖u i x - word.foldr (fun g y => g y) x‖ ≤ ε)
    (hmove : ∀ g ∈ gates, ‖g x - x‖ ≤ D) :
    ‖x‖ ≤ ε + L*D := by sorry
