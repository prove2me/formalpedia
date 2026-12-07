-- Prove2me | Theorems.hex_c9.hex_cd.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T07:48:53.607108+00:00
-- url     : https://prove2.me/theorems/c9cd0337-fe56-542b-8ad7-d4166ec7e8ad
-- title:
--   N2''' child B3'-KEY (corrected, repair R1): complete monotonicity extends the Hausdorff moment identity to fractional moments f x = ∫ u^(x-1) dγ
-- statement:
--   Child KEY of the Bernstein extension build (the extension crux of B3' $\texttt{changeOfVariables}$, the Laplace representation of a completely monotone function from its Hausdorff moments): let $f : (0,\infty) \to \mathbb{R}$ be completely monotone in the corrected sense (smooth on $(0,\infty)$ with $(-1)^n f^{(n)} \ge 0$ there), and let $\gamma$ be a finite measure on $[0,1]$ whose integer moments are the values of $f$ at the positive integers, $$f(k+1) = \int_{[0,1]} u^k \, \gamma(du) \qquad (k = 0, 1, 2, \dots).$$ Then for every real $x > 0$ the fractional moment $u^{x-1}$ is $\gamma$-integrable on $(0,1]$ and the moment identity extends from the integers to all of $(0,\infty)$: $$f(x) = \int_{(0,1]} u^{x-1} \, \gamma(du) \qquad (x > 0).$$ This is the analytic heart of Bernstein's representation theorem in this build: the integer moments alone do not control the singularity of $u^{x-1}$ at $0$ for $0 < x \le 1$ (a measure with density $u^{-1/2}$ on $(0,1]$ has all integer moments finite but $u^{x-1}$ non-integrable for $x \le 1/2$); the extension is extracted from complete monotonicity itself, through the Post-Widder approximants of the sibling leaf KEY-CONV. Combined with the mechanical change of variables $u = e^{-t}$ (sibling leaf B3-COV), it yields the Laplace representation $f(x) = \int_{[0,\infty)} e^{-xt} \, \sigma(dt)$ of B3'. Formalization Note: this node is the R1-corrected form of the KEY leaf as decomposed. The finiteness hypothesis on $\gamma$ is essential and cannot be dropped: without it, $f \equiv 0$ together with $\gamma = e^{1/u} \cdot \mathrm{Leb}$ on $(0, 1/2]$ satisfies every moment equation vacuously (each Bochner integral is the junk value $0$, the moments being non-integrable) while $u^{x-1}$ fails to be $\gamma$-integrable at every $x > 0$. In the B3' assembly the finiteness is discharged from $\gamma([0,1]) \ne \infty$; the complementary case is the junk corner just described, where the moment at $k = 0$ forces $f(1) = 0$ and complete monotonicity then forces $f \equiv 0$ on $(0,\infty)$.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build, KEY glue leaf of B3' (changeOfVariables, 1a2fc50a), corrected under repair R1, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key :
  ∀ (f : ℝ → ℝ) (γ : Measure ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    IsFiniteMeasure γ →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∀ x : ℝ, 0 < x → IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ ∧
      f x = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
  sorry

end Kyprianou.Ch09
