-- Prove2me | Theorems.hex_82.hex_57.Thm_SparseSDP_TwoSided_alg7_model_correct
-- name    : SparseSDP.TwoSided.alg7_model_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:48:25.280925+00:00
-- url     : https://prove2.me/theorems/82570f41-ed59-5005-88c8-fff917ae348a
-- title:
--   Algorithm 7: exact trajectory model and finite tape dependence
-- statement:
--   For every specified sparse-row implementation, the concrete charged Algorithm 7 agrees exactly with the pure trajectory model on every tape and from every starting cursor and operation counter. Its output cursor is
--
--   $$
--   c_{\rm out}=c_{\rm in}+T(d+2).
--   $$
--
--   Moreover, if two tapes agree on these $T(d+2)$ consumed slots, their output records are identical, even when their initial operation counters differ. Thus the counter and unconsumed tape suffix cannot influence the trajectory.
--
--   The model retains all sampled indices, normalized directions, Lánczos responses, clipped feedback, and Hamiltonian updates. This identity connects analysis of the finite sequence of fresh random blocks to the actual sparse-oracle program.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Algorithm 7 lines 1–17, p. 46, conditional-law setup Eqs. (245)–(248), pp. 49–50, and Hamiltonian representation Eqs. (350)–(352), pp. 61–62. Program-level refinement for the published tape/counter implementation.

import Mathlib
import Definitions.hex_11.hex_75.Def_SparseSDP_TwoSided_algorithmModel
open Matrix

theorem SparseSDP.TwoSided.alg7_model_correct {d k : ℕ} [NeZero d] [NeZero k]
    (P : SparseSDP.TwoSided.Consts) (M : Fin k → SparseSDP.TwoSided.Mat d)
    (acc : SparseSDP.TwoSided.RowAccess d k) (s : ℕ) (c ω R r : ℝ) (T : ℕ) (δ : ℝ)
    (hspec : acc.Spec M s c) :
    (∀ (tape : SparseSDP.TwoSided.Tape) (cur cnt : ℕ),
      ((SparseSDP.TwoSided.alg7 P acc s ω R r T δ).exec tape cur cnt).1 =
        (SparseSDP.TwoSided.Model.algModel P M s ω R r T δ tape cur,cur+T*(d+2))) ∧
    (∀ (tape tape' : SparseSDP.TwoSided.Tape) (cur cnt cnt' : ℕ),
      (∀ i,cur ≤ i → i < cur+T*(d+2) → tape i=tape' i) →
      ((SparseSDP.TwoSided.alg7 P acc s ω R r T δ).exec tape cur cnt).1.1 =
        ((SparseSDP.TwoSided.alg7 P acc s ω R r T δ).exec tape' cur cnt').1.1) := by sorry
