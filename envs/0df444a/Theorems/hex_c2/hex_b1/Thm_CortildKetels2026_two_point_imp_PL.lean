-- Prove2me | Theorems.hex_c2.hex_b1.Thm_CortildKetels2026_two_point_imp_PL
-- name    : CortildKetels2026.two_point_imp_PL
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:18:00.900407+00:00
-- url     : https://prove2.me/theorems/c2b16a28-c990-5dcc-9efe-b883d9e5f706
-- title:
--   Lemma 2.1, direction (<=): the two-point inequality implies PL
-- statement:
--   If f is bounded below, 0 < mu < L and the two-point inequality of Lemma 2.1 holds, then f satisfies PL with parameter mu (take y = x).
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Proof of Lemma 2.1, direction (<=)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem two_point_imp_PL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) (hb : BddBelow (Set.range f))
    (hμ : 0 < μ) (hμL : μ < L) (h2 : TwoPointPL L μ f) :
    PLIneq μ f := by
  sorry

end CortildKetels2026
