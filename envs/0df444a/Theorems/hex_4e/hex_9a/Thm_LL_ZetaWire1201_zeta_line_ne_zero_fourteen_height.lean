-- Prove2me | Theorems.hex_4e.hex_9a.Thm_LL_ZetaWire1201_zeta_line_ne_zero_fourteen_height
-- name    : LL_ZetaWire1201.zeta_line_ne_zero_fourteen_height
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T12:39:16.396151+00:00
-- url     : https://prove2.me/theorems/4e9a9936-8d39-5226-b525-38b22bd61280
-- title:
--   $\zeta(1/2+it)\ne0$ for $14<t\le14.13$
-- statement:
--   For every real $t$ with $14<t\le 14.13$, $\zeta(\tfrac12+it)\neq0$.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, book draft, Part I, Section 3.7.3.3, page 86; H. M. Edwards, Riemann's Zeta Function, Section 6.1

import Mathlib

open Complex
open scoped ComplexConjugate

namespace LL_ZetaWire1201
theorem zeta_line_ne_zero_fourteen_height {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by sorry
end LL_ZetaWire1201
