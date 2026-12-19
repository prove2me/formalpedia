-- Prove2me | Theorems.hex_84.hex_15.Thm_PriorAgnosticAgg_RegGen_weighted_exp_mean
-- name    : PriorAgnosticAgg.RegGen_weighted_exp_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:52:08.580364+00:00
-- url     : https://prove2.me/theorems/841504dd-5222-5b3e-a215-446d5be84328
-- title:
--   Weighted exponential means $E_{k,w}$, $0<|k|\le3$, are general-minimax
-- statement:
--   **Weighted exponential means are general-minimax for $0<|k|\le3$, for every weight.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   For a weight $w\in[0,1]$ and a real $k\neq0$, the weighted exponential (quasi-arithmetic) mean is
--   $$E_{k,w}(x_1,x_2)=\frac1k\log\bigl(w\,e^{kx_1}+(1-w)\,e^{kx_2}\bigr).$$
--   For every $w\in[0,1]$ and every $k$ with $0<|k|\le3$,
--   $$R_{\mathrm{Gen}}(E_{k,w})=\tfrac14 .$$
--
--   Exponential means are the translation-equivariant quasi-arithmetic means. The result shows that a weighted version, which trusts one expert more than the other, stays minimax-optimal uniformly in the weight. For $w=\tfrac12$ the symmetric exponential means are known to be minimax exactly for $|k|\le6$; the uniform-in-$w$ range proved here is $|k|\le3$.
--
--   **Formalization Note.** `Real.log` and `Real.exp` are the natural logarithm and exponential.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_exp_mean (w k : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk0 : k ≠ 0) (hk : |k| ≤ 3) :
    RegGen.{u} (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
      = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
