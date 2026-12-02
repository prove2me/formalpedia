-- Prove2me | Theorems.hex_5e.hex_e7.Thm_SparseSDP_TwoSided_alg7_round_cost
-- name    : SparseSDP.TwoSided.alg7_round_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T16:05:15.473198+00:00
-- url     : https://prove2.me/theorems/5ee7a49b-b68b-5ac2-b618-e5a24536ba3c
-- title:
--   Equations (355)–(357): the charged round-by-round runtime of Algorithm 7
-- statement:
--   Consider Algorithm 7 under its standing sparse-row hypotheses, with matrix dimension $d$, $k$ constraints, row sparsity $s$, and row-reader constant $c$. Let $T\ge1$ be its round count, and let $Q$ bound every prescribed Lánczos iteration budget. From every tape cursor and operation counter, the algorithm charges at most
--
--   $$
--   2000(c+1)T\left(Qds\min\{T,k,d/s\}+d+ks\right)
--   $$
--
--   additional operations. The bound holds on every tape, including early Lánczos breakdown and the sparse-to-dense crossover.
--
--   This explicit bound separates the program-level operation accounting in Equations (355)–(357) from the subsequent logarithmic estimates on $T$ and $Q$. In particular, it can be applied to calls made inside a larger charged program.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Section 7.8 runtime analysis, Eqs. (350)–(357), pp. 61–62. The uniform degree bound Q and numerical constant 2000 give an explicit operation-count refinement of the same accounting.

import Mathlib
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
open Matrix

theorem SparseSDP.TwoSided.alg7_round_cost {d k : ℕ} [NeZero d] [NeZero k]
    (P : SparseSDP.TwoSided.Consts) (M : Fin k → SparseSDP.TwoSided.Mat d)
    (acc : SparseSDP.TwoSided.RowAccess d k) (s : ℕ) (c ω R r δ : ℝ) (T : ℕ)
    (hyp : SparseSDP.TwoSided.Alg7Hyp M acc s c ω R r δ) (hT : 1 ≤ T)
    (Q : ℝ) (hQ : ∀ idx<T, (SparseSDP.TwoSided.kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ∀ (tape : SparseSDP.TwoSided.Tape) (cur cnt : ℕ),
      (((SparseSDP.TwoSided.alg7 P acc s ω R r T δ).exec tape cur cnt).2 : ℝ) ≤
        cnt+2000*(c+1)*T*(Q*((d : ℝ)*s*min (T : ℝ) (min (k : ℝ) ((d : ℝ)/s)))+d+k*s) := by sorry
