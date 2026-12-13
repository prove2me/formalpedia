-- Prove2me | Theorems.hex_7a.hex_8e.Thm_Helfgott_psiCert_book
-- name    : Helfgott.psiCert_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T07:08:15.430427+00:00
-- url     : https://prove2.me/theorems/7a8e461f-2a2e-5822-98a9-c220d5e746e4
-- title:
--   (P): explicit Schoenfeld-type bound for Chebyshev psi on [1500, 10^10]
-- statement:
--   For every real x with 1500 <= x <= 10^10, |psi(x) - x| <= (4/5) * sqrt(x), where psi is Chebyshev's psi function. This is hypothesis (P) of the note mobius003.tex; it is the explicit prime-counting input, classically obtained from the zeros of zeta up to the Schoenfeld height.
-- source:
--   https://github.com/Garald1/RSBounds (Schoenfeld1976 targets; note mobius003.tex)

import Mathlib

theorem Helfgott.psiCert_book :
    ∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 →
      |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x := by sorry
