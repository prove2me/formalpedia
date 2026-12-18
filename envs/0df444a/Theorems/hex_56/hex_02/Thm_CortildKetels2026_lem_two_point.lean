-- Prove2me | Theorems.hex_56.hex_02.Thm_CortildKetels2026_lem_two_point
-- name    : CortildKetels2026.lem_two_point
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:16:46.530495+00:00
-- url     : https://prove2.me/theorems/5602159d-9bed-541e-8e49-c52790c38b42
-- title:
--   Lemma 2.1: for L-smooth f and 0 < mu < L, PL holds if and only if the two-point inequality holds
-- statement:
--   Let f be L-smooth and bounded below, 0 < mu < L. Then f satisfies PL with parameter mu if and only if for all x, y: f(y) - f(x) + [sqrt(2 mu (f(y) - inf f)) - L |y - x + grad f(x)/L|]_+^2 / (2(L - mu)) <= -|grad f(x)|^2/(2L) + (L/2)|y - x + grad f(x)/L|^2.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Lemma 2.1 (lem:2PointPL)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem lem_two_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) (hf : LSmooth L f) (hb : BddBelow (Set.range f))
    (hμ : 0 < μ) (hμL : μ < L) :
    PLIneq μ f ↔ TwoPointPL L μ f := by
  sorry

end CortildKetels2026
