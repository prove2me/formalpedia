-- Prove2me | Theorems.hex_6f.hex_9b.Thm_LL_ZetaWire1201_zeta_right_strip_ne_zero_twelve_thirteen
-- name    : LL_ZetaWire1201.zeta_right_strip_ne_zero_twelve_thirteen
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T12:38:12.838736+00:00
-- url     : https://prove2.me/theorems/6f9bead6-77c5-5906-9731-3aaf0bc27e9c
-- title:
--   $\zeta(s)\ne0$ for $1/2<\Re s<1$, $12<\Im s\le13$
-- statement:
--   For every complex $\rho$ with $\tfrac12<\Re\rho<1$ and $12<\Im\rho\le 13$, $\zeta(\rho)\neq0$.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, book draft, Part I, Section 3.7.3.3, page 86; H. M. Edwards, Riemann's Zeta Function, Section 6.1

import Mathlib

open Complex
open scoped ComplexConjugate

namespace LL_ZetaWire1201
theorem zeta_right_strip_ne_zero_twelve_thirteen {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 12 < ρ.im) (ht : ρ.im ≤ 13) : riemannZeta ρ ≠ 0 := by sorry
end LL_ZetaWire1201
