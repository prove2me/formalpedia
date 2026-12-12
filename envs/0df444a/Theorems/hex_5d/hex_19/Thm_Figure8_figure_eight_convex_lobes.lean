-- Prove2me | Theorems.hex_5d.hex_19.Thm_Figure8_figure_eight_convex_lobes
-- name    : Figure8.figure_eight_convex_lobes
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-11T22:46:54.941355+00:00
-- url     : https://prove2.me/theorems/5d193c8c-919b-505a-be7b-58c1d336fefe
-- title:
--   The figure-eight has convex lobes
-- statement:
--   **Theorem (convex lobes; Fujiwara–Montgomery 2005, computer-assisted by Kapela–Zgliczyński 2003).** There exist $x$ and $T$ with `IsFigureEight 3 x T` and a convex set $K \subseteq \mathbb{C}$ with nonempty interior whose boundary is exactly the right lobe $x([0, T/2])$. By the half-period symmetry the left lobe is the mirror image of $\partial K$ across the imaginary axis.
--
--   This strengthens the Chenciner–Montgomery existence theorem, which only shows each lobe is star-shaped.
-- source:
--   Fujiwara, Montgomery, Convexity of the figure eight solution to the three-body problem, Pacific J. Math. 219 (2005) 271-283, https://arxiv.org/abs/math/0308252, main theorem; also Kapela, Zgliczynski, Nonlinearity 16 (2003) 1899-1918, https://arxiv.org/abs/math/0304404

import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8

open ComplexConjugate

namespace Figure8

/-- **Convex lobes** (Fujiwara–Montgomery 2005; computer-assisted: Kapela–Zgliczyński 2003).
There is a figure-eight choreography whose right lobe is the boundary of a convex set with
nonempty interior (the left lobe is its mirror image). -/
theorem figure_eight_convex_lobes :
    ∃ x T, IsFigureEight 3 x T ∧
      ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Set.Icc 0 (T / 2) := by sorry

end Figure8
