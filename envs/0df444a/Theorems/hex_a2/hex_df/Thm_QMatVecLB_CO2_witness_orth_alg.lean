-- Prove2me | Theorems.hex_a2.hex_df.Thm_QMatVecLB_CO2_witness_orth_alg
-- name    : QMatVecLB.CO2.witness_orth_alg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:51.387488+00:00
-- url     : https://prove2.me/theorems/a2df819f-1590-50bf-9346-e4ba8241cb71
-- title:
--   The witness annihilates every r-fold run statistic of a t-query algorithm
-- statement:
--   Let $\mathcal A$ be a $t$-query algorithm for the function oracle, run on the hard instance $f_A$, with outcome law $P_A$. Let $r$ satisfy $2tr<n$ and let $g$ be any real function of $r$ outcomes. If $A$ has independent $N(0,1)$ entries and $q$ is the dual witness, then
--   $$\mathbb E\Big[q(A)\sum_{z_1,\dots,z_r}\Big(\prod_{l=1}^rP_A(z_l)\Big)g(z_1,\dots,z_r)\Big]=0 .$$
--
--   Together with the correlation and second-moment bounds, this yields the lower bound $t\ge 2^{-1}n/r$ when $r=O(\log n)$ repetitions suffice for amplification.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Lemma 3.3 (lower bound from a dual witness) applied with Lemma 3.1

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem witness_orth_alg {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) (r : ℕ) (hr : 2 * t * r < n)
    (g : (Fin r → FunQuery n k × W) → ℝ) :
    ∫ A, witness A * ∑ z : Fin r → FunQuery n k × W, (∏ l, outProb alg A (z l)) * g z
      ∂gaussMat n = 0 := by sorry

end QMatVecLB.CO2
