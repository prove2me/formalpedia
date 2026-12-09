-- Prove2me | Theorems.hex_da.hex_be.Thm_Helfgott_divB_eq_of_mem_book
-- name    : Helfgott.divB_eq_of_mem_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T09:12:02.172942+00:00
-- url     : https://prove2.me/theorems/dabebb0a-c230-50af-912b-1f176920fb72
-- title:
--   The divisor of an entire function at an interior point is disc-independent
-- statement:
--   Let $f$ be entire and let $u$ lie in both closed discs $\overline{B(c,R)}$ and $\overline{B(c',R')}$. Then the multiplicity of $u$ as a zero of $f$ computed on either disc coincides.
-- source:
--   TernaryGoldbach.Explicit.ExplicitFormula.divB_eq_of_mem

import Mathlib
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
open Complex Metric
open scoped Real

namespace Helfgott

theorem divB_eq_of_mem_book {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' u : ℂ} {R R' : ℝ}
    (hu : u ∈ Metric.closedBall c R) (hu' : u ∈ Metric.closedBall c' R') :
    divB f c R u = divB f c' R' u := by sorry

end Helfgott
