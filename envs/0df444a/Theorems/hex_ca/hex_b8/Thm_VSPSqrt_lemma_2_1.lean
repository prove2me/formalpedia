-- Prove2me | Theorems.hex_ca.hex_b8.Thm_VSPSqrt_lemma_2_1
-- name    : VSPSqrt.lemma_2_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:38:18.755123+00:00
-- url     : https://prove2.me/theorems/cab85321-d1d1-5e85-b893-d41b184805f1
-- title:
--   Lemma 2.1 — surprise of a complete partition
-- statement:
--   Let $\mathsf T$ be a complete partition of $\mathbb R^n\times\mathrm{Sym}(\mathbb R^n)$ into at most $2^d$ measurable rectangles. For $(Y,G)\sim\gamma_n\otimes\mathrm{GOE}(n)$, let $a_{\mathsf T}+b_{\mathsf T}=\log\frac1{\gamma_n(A)}+\log\frac1{\mathrm{GOE}(n)(B)}$ be the surprise of the rectangle $A\times B$ containing $(Y,G)$. Then:
--
--   1. for every $v\ge0$,
--   $$\Pr\bigl(a_{\mathsf T}+b_{\mathsf T}>d\log2+v\bigr)\le e^{-v};$$
--   2. for all $u\ge0$ and $q\ge1$,
--   $$\|a_{\mathsf T}+b_{\mathsf T}+u\|_q\le d\log 2+u+q .$$
--
--   The lemma controls how unlikely the cell of a random input can be. It is used in Theorem 3.1 and Lemma 3.6.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 2.3, Lemma 2.1, p. 6

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_2_1 (n d : ℕ) (T : RectPartition (Vec n) (Mat n) d) :
    (∀ v : ℝ, 0 ≤ v →
      gaussPair n {p | (d : ℝ) * Real.log 2 + v < surprise n T p} ≤
        ENNReal.ofReal (Real.exp (-v))) ∧
    ∀ u q : ℝ, 0 ≤ u → 1 ≤ q →
      eLpNorm (fun p => surprise n T p + u) (ENNReal.ofReal q) (gaussPair n) ≤
        ENNReal.ofReal ((d : ℝ) * Real.log 2 + u + q) := by sorry
end VSPSqrt
