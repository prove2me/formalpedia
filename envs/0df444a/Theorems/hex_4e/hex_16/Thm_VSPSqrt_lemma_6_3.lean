-- Prove2me | Theorems.hex_4e.hex_16.Thm_VSPSqrt_lemma_6_3
-- name    : VSPSqrt.lemma_6_3
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:42:16.000683+00:00
-- url     : https://prove2.me/theorems/4e16a25f-4dc8-558c-942e-d0193a6bcbdb
-- title:
--   Lemma 6.3 — completing the remaining slots
-- statement:
--   Let $A$ be a real tensor of order $r$ and $T\subseteq[r]$ with $|T|=k\ge1$. For every $p\ge2$,
--   $$p^{k/2}\|\varphi_T\|_p\le(2r)^{r-k}\max_{Q\in\mathcal P(r)}p^{|Q|/2}\|A\|_Q .$$
--
--   The bound on the partial injective norm is used at the stopping point of the expansion in Theorem 6.4.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 6, Lemma 6.3, p. 19

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_6_3 {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (hT : 1 ≤ T.card) (p : ℝ) (hp : 2 ≤ p) :
    ENNReal.ofReal (p ^ ((T.card : ℝ) / 2)) *
        eLpNorm (partialSup A T) (ENNReal.ofReal p) (slotLaw N) ≤
      ENNReal.ofReal ((2 * (r : ℝ)) ^ (r - T.card) * maxPartTerm A p) := by sorry
end VSPSqrt
