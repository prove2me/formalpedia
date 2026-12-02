-- Prove2me | Theorems.hex_94.hex_ce.Thm_SparseSDP_TwoSided_alg7_cost
-- name    : SparseSDP.TwoSided.alg7_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:17:29.109875+00:00
-- url     : https://prove2.me/theorems/94cee7ce-c174-595d-b632-affdc9da5c97
-- title:
--   Theorem 7.1, Equation (227): the charged running time of Algorithm 7
-- statement:
--   Fix the positive algorithm constants and a row-reader cost constant $c$. There are constants $C>0$ and $\kappa\in\mathbb N$ depending only on these choices such that the following holds for every normalized sparse game satisfying the standing hypotheses. Write $d$ for the matrix dimension, $k$ for the number of constraints, $s$ for row sparsity, $R,r>0$ for the radii, and $\omega>0$ for the operator-norm bound. For accuracy $0<\varepsilon\le Rr\omega$ and failure parameter $0<\delta<1$, put $\gamma=Rr\omega/\varepsilon$ and $L=\log(2+d+k+\gamma+1/\delta)$. On every tape, Algorithm 7 at its prescribed round count has charged cost at most
--
--   $$
--   C\left(ds\min\{\gamma^2,k,d/s\}\gamma^{5/2}+(d+ks)\gamma^2\right)L^\kappa.
--   $$
--
--   This is the deterministic running-time clause of Theorem 7.1. Separating it from the probability guarantee permits the operation-count analysis to be verified independently of concentration and numerical accuracy.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Theorem 7.1, Eq. (227), pp. 44–45, running-time proof Section 7.9, pp. 61–63.

import Mathlib
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
open Matrix

theorem SparseSDP.TwoSided.alg7_cost (P : SparseSDP.TwoSided.Consts) (c : ℝ) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ {d k : ℕ} [NeZero d] [NeZero k]
      (M : Fin k → SparseSDP.TwoSided.Mat d) (acc : SparseSDP.TwoSided.RowAccess d k)
      (s : ℕ) (ω R r ε δ : ℝ), SparseSDP.TwoSided.Alg7Hyp M acc s c ω R r δ →
      0 < ε → ε ≤ R * r * ω → ∀ tape : SparseSDP.TwoSided.Tape,
      (SparseSDP.TwoSided.runCost
        (SparseSDP.TwoSided.alg7 P acc s ω R r
          ⌈P.CT * (R * r * ω / ε) ^ 2 * SparseSDP.TwoSided.lamP k d δ⌉₊ δ) tape : ℝ) ≤
        C * ((d : ℝ) * s * min ((R * r * ω / ε) ^ 2) (min (k : ℝ) ((d : ℝ) / s)) *
              (R * r * ω / ε) ^ (5 / 2 : ℝ) +
            ((d : ℝ) + k * s) * (R * r * ω / ε) ^ 2) *
          SparseSDP.TwoSided.polyL d k (R * r * ω / ε) δ ^ κ := by sorry
