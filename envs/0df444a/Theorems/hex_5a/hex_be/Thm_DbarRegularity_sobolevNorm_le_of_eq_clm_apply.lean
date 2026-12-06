-- Prove2me | Theorems.hex_5a.hex_be.Thm_DbarRegularity_sobolevNorm_le_of_eq_clm_apply
-- name    : DbarRegularity.sobolevNorm_le_of_eq_clm_apply
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T22:01:29.3229+00:00
-- url     : https://prove2.me/theorems/5abe2305-7f2c-5ce9-9523-fff8ff6bc3d2
-- title:
--   Multiplication by a map smooth up to the boundary is bounded in W^{k,p} of the unit disk
-- statement:
--   Let $E,F$ be real normed spaces, $k\in\mathbb{N}$, $1\le p\le\infty$, and let $M:\mathbb{C}\to\mathrm{Hom}_{\mathbb{R}}(E,F)$ be $C^k$ on the closed unit disk $\bar D$. Then there is a constant $C\ge0$ such that for all $f:\mathbb{C}\to E$ that are $C^k$ on the open unit disk $D$ and all $h:\mathbb{C}\to F$ with $h(z)=M(z)f(z)$ for $z\in D$,
--   $$\|h\|_{W^{k,p}(D)}\le C\,\|f\|_{W^{k,p}(D)}.$$
--
--   Role: multiplication by matrices that are smooth up to the boundary is bounded on $W^{k,p}(D)$; used to move Sobolev bounds through a change of frame.
--
--   **Formalization Note** $\|\varphi\|_{W^{k,p}(D)}$ is `DbarRegularity.sobolevNorm k p (ball 0 1) φ`, the sum over $j\le k$ of the $L^p(D)$ norms of `iteratedFDeriv ℝ j φ` (values in `ℝ≥0∞`). $C^k$ on $\bar D$ is `ContDiffOn ℝ k M (closedBall 0 1)`. Since $h$ is only constrained on $D$, the hypothesis is pointwise on `ball 0 1`.
-- source:
--   Standard fact on Sobolev spaces; used in H. Hofer, Invent. Math. 114 (1993), § 3

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- Multiplication by an operator-valued map that is `C^k` on the closed unit disk is bounded in
`W^{k,p}` of the open unit disk `D`, `1 ≤ p`: there is a constant `C` such that
`‖h‖_{W^{k,p}(D)} ≤ C ‖f‖_{W^{k,p}(D)}` whenever `f` is `C^k` on `D` and `h(z) = M(z) f(z)` on `D`. -/
theorem sobolevNorm_le_of_eq_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (M : ℂ → E →L[ℝ] F) (hM : ContDiffOn ℝ k M (closedBall 0 1)) :
    ∃ C : ℝ≥0, ∀ (f : ℂ → E) (h : ℂ → F), ContDiffOn ℝ k f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, h z = M z (f z)) →
      sobolevNorm k p (ball 0 1) h ≤ C * sobolevNorm k p (ball 0 1) f := by
  sorry

end DbarRegularity
