-- Prove2me | Theorems.hex_85.hex_9c.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_stein_square
-- name    : OAI.Analysis.Fourier.LocalSmoothing.Comparator.stein_square
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T08:37:39.068002+00:00
-- url     : https://prove2.me/theorems/859c1e66-4c4d-59b4-9a31-ac5d3063856b
-- title:
--   Theorem 11.1 — Stein's square function estimate
-- statement:
--   OpenAI, p. 34: “**Theorem 11.1.** Let $n \geq 2$ and $2 \leq p < \infty$. If $\alpha > \max\left\{\frac12,\, n\left(\frac12 - \frac1p\right)\right\}$, then $\|\mathcal G_\alpha f\|_p \leq C_{n,p,\alpha} \|f\|_p$ for $f \in \mathcal S(\mathbb R^n)$, and $\mathcal G_\alpha$ extends to $L^p(\mathbb R^n)$.” Here, pp. 33–34: “Stein introduced a square function to study the convergence of Bochner–Riesz means [73, §18, (18.1)]. For the Euclidean means $B^\alpha_r$, with multiplier $(1 - |\xi|^2/r^2)^\alpha_+$, it measures the change with radius: $\mathcal G_\alpha f(x) = \left(\int_0^\infty |r\partial_r B^\alpha_r f(x)|^2 \frac{\mathrm dr}{r}\right)^{1/2}$.”
--
--   The statement: for every integer $n \geq 2$ and all real $p \geq 2$ and $\alpha > \max\{1/2,\, n(1/2 - 1/p)\}$, there is $C > 0$ such that for every complex-valued Schwartz function $f$ on $\mathbb R^n$ the square function $\mathcal G_\alpha f$ (`Stein.literalSteinSquareFunction α f`, a function with values in $[0, \infty]$) belongs to $L^p(\mathbb R^n)$ and
--   $$\|\mathcal G_\alpha f\|_{L^p(\mathbb R^n)} \leq C\,\|f\|_{L^p(\mathbb R^n)}.$$
--   The derivative $\partial_r$ is Mathlib's `deriv` of $r \mapsto B^\alpha_r f(x)$, which is $0$ at a point of non-differentiability.
--
--   *Formalization note.* Only the bound for Schwartz functions is stated; the extension of $\mathcal G_\alpha$ to $L^p(\mathbb R^n)$ is not part of this statement.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release preprint, October 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf, p. 34, Theorem 11.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LocalSmoothing.lean (result family 079), Apache License 2.0

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Definitions.hex_3c.hex_9b.Def_EuclideanLocalSmoothing

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator

theorem stein_square :
    ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 ≤ p →
      max (1 / 2) ((n : ℝ) * (1 / 2 - 1 / p)) < α →
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (Stein.literalSteinSquareFunction α f) (ENNReal.ofReal p) volume ∧
        eLpNorm (Stein.literalSteinSquareFunction α f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end OAI.Analysis.Fourier.LocalSmoothing.Comparator
