-- Prove2me | Theorems.hex_bc.hex_37.Thm_VSPSqrt_theorem_3_1
-- name    : VSPSqrt.theorem_3_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:38:54.032955+00:00
-- url     : https://prove2.me/theorems/bc372b47-7df7-5480-842f-ea364cb5d10d
-- title:
--   Theorem 3.1 — complete-partition estimate
-- statement:
--   There is an absolute constant $C>0$ with the following property. For every $n$, every $d\ge0$, every integer $k\ge1$, and every complete partition $\mathsf T$ of $\mathbb R^n\times\mathrm{Sym}(\mathbb R^n)$ into at most $2^d$ measurable rectangles,
--   $$\mathbb E\bigl|\mathbb E[F_k(Y,G)\mid\mathsf T]\bigr|\le C^k\,k!\,(d+k^2)^k .$$
--   The expectation is under $Y\sim\gamma_n$ and $G\sim\mathrm{GOE}(n)$ independent. The left side is $\sum_{\text{cells }R}\bigl|\int_RF_k\bigr|$.
--
--   This is the central analytic estimate: the dimension-free cancellation of the degree-$(2k,k)$ Gaussian kernel over any protocol's rectangle partition. Combined with Lemmas 3.3–3.6 it gives the lower bound of Theorem 1.1.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 3, Theorem 3.1, eq. (3.1), p. 7 (proved in Section 4.3)

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem theorem_3_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d k : ℕ), 1 ≤ k → ∀ T : RectPartition (Vec n) (Mat n) d,
      condAbsMean k n T ≤ C ^ k * (k.factorial : ℝ) * ((d : ℝ) + (k : ℝ) ^ 2) ^ k := by sorry
end VSPSqrt
