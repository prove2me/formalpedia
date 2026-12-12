-- Prove2me | Theorems.hex_9f.hex_3d.Thm_Helfgott_psi_b23_gap
-- name    : Helfgott.psi_b23_gap
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:46:16.726918+00:00
-- url     : https://prove2.me/theorems/9f3dbe3e-81d1-5a3c-b587-e22877dcd2e6
-- title:
--   RS75 b=23 row: |psi(x)-x| < 0.00020211*x for x >= exp(23) (certificate)
-- statement:
--   The Rosser--Schoenfeld (1975) $b=23$ row under finite RH: for all real $x\ge e^{23}$, $|\psi(x)-x|<0.00020211\,x$. Proved in the source formalization from RH up to height $1894438.5122$ (following Platt\'s verification); this is the asymptotic kernel gap behind Helfgott\'s explicit Chebyshev bounds.
-- source:
--   Rosser & Schoenfeld 1975; Garald1/RSBounds RosserSchoenfeld1975.lean (psi_error_b23), from FiniteRH 1894438.5122.

import Mathlib
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem psi_b23_gap : ∀ x : ℝ, Real.exp 23 ≤ x →
    |Chebyshev.psi x - x| < 0.00020211 * x := by sorry

end Helfgott
