-- Prove2me | Theorems.hex_80.hex_7b.Thm_SparseSDP_TwoSided_gap_regret_eq
-- name    : SparseSDP.TwoSided.gap_regret_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:00:17.985189+00:00
-- url     : https://prove2.me/theorems/807b23d6-a36d-5fab-af34-3b6e39aa3edc
-- title:
--   Equation (236): average game gap equals total regret per round
-- statement:
--   Let $M_1,\ldots,M_k$ be real symmetric payoff matrices and let $T>0$ rounds specify the rank-one matrix plays and sampled constraints. Let $X^{\rm out}$ and $z^{\rm out}$ be the averages prescribed in Algorithm 7, and let $E_X(T)$ and $E_y(T)$ be its two cumulative regrets. Then
--
--   $$
--   \operatorname{Gap}(X^{\rm out},z^{\rm out})=\frac{E_X(T)+E_y(T)}{T}.
--   $$
--
--   This deterministic identity combines the separate regret bounds into a saddle-point guarantee. It holds for any list of rounds with symmetric payoff matrices; it does not require the rounds to follow a particular sampling law.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Section 7.1, Eqs. (229), (230), (236), pp. 46–48.

import Mathlib
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
open Matrix

theorem SparseSDP.TwoSided.gap_regret_eq {d k : ℕ} [NeZero d] [NeZero k]
    (M : Fin k → SparseSDP.TwoSided.Mat d) (hM : ∀ j, (M j).IsHermitian) (R r : ℝ)
    (rs : List (SparseSDP.TwoSided.Round d k)) (hT : 0 < rs.length) :
    SparseSDP.TwoSided.gap M R r (SparseSDP.TwoSided.Xout R rs)
      (SparseSDP.TwoSided.zout r rs) =
      (SparseSDP.TwoSided.EX M R r rs + SparseSDP.TwoSided.Ey M R r rs) / rs.length := by sorry
