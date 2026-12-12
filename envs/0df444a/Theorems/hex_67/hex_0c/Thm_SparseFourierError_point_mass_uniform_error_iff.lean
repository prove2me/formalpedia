-- Prove2me | Theorems.hex_67.hex_0c.Thm_SparseFourierError_point_mass_uniform_error_iff
-- name    : SparseFourierError.point_mass_uniform_error_iff
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T19:06:19.855432+00:00
-- url     : https://prove2.me/theorems/670c7cf9-7919-5da2-a362-d8a4e045b2db
-- title:
--   Sharp uniform error for a point mass with one Fourier frequency absent
-- statement:
--   Let $n\ge1$ and $a,k\in\mathbb Z/n\mathbb Z$, and write $\delta_a$ for the function equal to $1$ at $a$ and $0$ elsewhere. There exists a complex-valued function $f$ with vanishing discrete Fourier coefficient $\widehat f(k)=0$ and $|f(j)-\delta_a(j)|\le\varepsilon$ at every $j$ if and only if $\varepsilon\ge1/n$. The bound is attained with error exactly $1/n$ at every position. The Lean statement uses Mathlib's counting-measure DFT.
-- source:
--   Lean handoff R32, the general approximation lower bound for a point mass under omitted Fourier support. Attainment follows by removing one coefficient using Mathlib's inverse DFT.

import Mathlib

theorem SparseFourierError.point_mass_uniform_error_iff {n : ℕ} [NeZero n] (a k : ZMod n) (ε : ℝ) :
    (∃ f : ZMod n → ℂ, ZMod.dft f k = 0 ∧
      ∀ j, ‖f j - (Pi.single a (1 : ℂ) : ZMod n → ℂ) j‖ ≤ ε) ↔ 1 / (n : ℝ) ≤ ε := by sorry
