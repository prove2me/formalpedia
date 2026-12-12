-- Prove2me | Theorems.hex_51.hex_b9.Thm_VSPSqrt_lemma_5_1
-- name    : VSPSqrt.lemma_5_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:41:21.939041+00:00
-- url     : https://prove2.me/theorems/51b9dc2a-aa13-5769-ac31-217e3fe9782a
-- title:
--   Lemma 5.1 — a tail test for sub-Gaussianity
-- statement:
--   Let $P$ be a probability law on $\mathbb R^n$ and $Y\sim P$. Suppose that for every unit vector $v$ and every $x>0$,
--   $$\Pr\bigl(|\langle v,Y\rangle|\ge x\bigr)\le e^{2-x^2/6}.$$
--   Then $P$ is $\mathrm{SG}(5)$, that is, $\|\langle v,Y\rangle\|_q\le5\sqrt q$ for every unit $v$ and every real $q\ge1$.
--
--   This is the stopping test of the decomposition in Theorem 5.2.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 5, Lemma 5.1, eq. (5.1), p. 16

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_5_1 (n : ℕ) (P : Measure (Vec n)) [IsProbabilityMeasure P]
    (h : ∀ v : Vec n, ‖v‖ = 1 → ∀ x : ℝ, 0 < x →
      P {Y | x ≤ |inner ℝ v Y|} ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6))) :
    IsSG P 5 := by sorry
end VSPSqrt
