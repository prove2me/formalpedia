-- Prove2me | Theorems.hex_8e.hex_23.Thm_LefebvreLemmas_ineq_harmonic_tail_ge_half
-- name    : LefebvreLemmas.ineq_harmonic_tail_ge_half
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.663488+00:00
-- url     : https://prove2.me/theorems/8e23838b-3382-5514-b0ad-3039ab717516
-- title:
--   Harmonic half
-- statement:
--   For every integer $n \ge 1$,
--   $$\sum_{k=n+1}^{2n} \frac{1}{k} \ge \frac{1}{2}.$$
--   (The block estimate behind Oresme's proof that the harmonic series diverges.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (N. Oresme, divergence of the harmonic series).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_harmonic_tail_ge_half (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (n + 1) (2 * n), 1 / (k : ℝ) := by sorry

end LefebvreLemmas
