-- Prove2me | Theorems.hex_51.hex_65.Thm_PriorAgnosticAgg_RegGen_weighted_quasi_arith_mean
-- name    : PriorAgnosticAgg.RegGen_weighted_quasi_arith_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:53:43.79721+00:00
-- url     : https://prove2.me/theorems/5165abfa-067e-5ead-8389-71886a16a6f5
-- title:
--   Weighted quasi-arithmetic means between $x$ and $x^4$ are general-minimax
-- statement:
--   **A general criterion for weighted quasi-arithmetic means.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   Fix a weight $w\in[0,1]$ and a generator $g:[0,1]\to\mathbb R$ such that
--
--   1. $g$ is strictly increasing on $[0,1]$;
--   2. $g$ is convex on $[0,1]$;
--   3. $s\mapsto g(s^{1/4})$ is concave on $[0,1]$.
--
--   Let $f$ be a measurable function with values in $[0,1]$ on $[0,1]^2$ that solves
--   $$g\bigl(f(x_1,x_2)\bigr)=w\,g(x_1)+(1-w)\,g(x_2)\qquad(x_1,x_2\in[0,1]),$$
--   that is, $f$ is the weighted quasi-arithmetic mean $M_{g,w}=g^{-1}\bigl(w\,g(x_1)+(1-w)\,g(x_2)\bigr)$. Then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   Conditions 2 and 3 say that $g$ is "between" the generators $x$ and $x^4$. Examples are $g(x)=x^p$ with $1\le p\le4$ (weighted power means) and $g(x)=e^{kx}$ with $0<k\le3$ (weighted exponential means). The criterion turns the minimax question for a whole family of weighted means into two one-variable convexity checks.
--
--   **Formalization Note.** Condition 3 is `ConcaveOn ℝ (Set.Icc 0 1) (fun s => g (s ^ (1/4 : ℝ)))` with the real power `Real.rpow`. The aggregator is given implicitly by the equation above rather than through $g^{-1}$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_quasi_arith_mean (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (g : ℝ → ℝ)
    (hg : StrictMonoOn g (Set.Icc (0:ℝ) 1)) (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) g)
    (hcc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fun s => g (s ^ (1 / 4 : ℝ))))
    (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hf01 : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f x₁ x₂ ∈ Set.Icc (0:ℝ) 1)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, g (f x₁ x₂) = w * g x₁ + (1 - w) * g x₂) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
