-- Prove2me | Theorems.hex_a6.hex_2b.Thm_MindUpload_MergeBudget_pairF1BudgetCertificate
-- name    : MindUpload.MergeBudget.pairF1BudgetCertificate
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T12:38:19.51978+00:00
-- url     : https://prove2.me/theorems/a62bd71c-663f-53ff-9e30-7d5272af2e49
-- title:
--   An exact optimality certificate for budgeted segmentation merges under pairwise F1
-- statement:
--   The acquisition plan proposes recording false merges and the human effort spent proofreading reference image volumes. Consider a fixed reference volume and a finite pool $P$ of pairwise disjoint candidate corrections, each merging two predicted components. No component occurs in two candidate merges, so the increments to predicted same-component pairs are additive. Each correction has the same unit cost. At most $k$ corrections may be accepted.
--
--   Write $A$ for the baseline number of correctly co-clustered pairs, and $B>0$ for the sum of the reference and predicted co-clustered pair counts. For a candidate $i$, let $a_i$ be its increment in correctly co-clustered pairs and $b_i\ge0$ its increment in all predicted co-clustered pairs. The pairwise F1 score of a selection $T\subseteq P$ is $2r(T)$, where
--   $$
--    r(T)=\frac{A+\sum_{i\in T} a_i}{B+\sum_{i\in T} b_i}.
--   $$
--   Given a feasible selection $S$, set $w_i=a_i-r(S)b_i$. Prove that $S$ maximizes $r(T)$ over all $T\subseteq P$ with $|T|\le k$ if and only if there is a real number $\lambda\ge0$ such that
--   $$
--    |S|<k\ \Longrightarrow\ \lambda=0,\qquad
--    w_i\ge\lambda\ (i\in S),\qquad
--    w_j\le\lambda\ (j\in P\setminus S).
--   $$
--   The certificate handles ties, zero budget, and the choice to leave budget unspent. Ranking by the individual precision $a_i/b_i$ can fail: with $A=2$, $B=11$, $k=1$ and increments $(1,1)$ and $(4,6)$, the smaller merge has higher precision but the larger merge gives higher global F1.
--
--   This benchmark model uses the standard ratio-to-linear comparison from fractional programming (Dinkelbach, 1967, doi:10.1287/mnsc.13.7.492). It assumes known reference counts and independent additive corrections, and does not cover overlapping merges, split decisions, unequal costs, or effects on neural function.
-- source:
--   https://mind-upload.com/future.html

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MindUpload.MergeBudget

theorem pairF1BudgetCertificate {I : Type} [DecidableEq I]
    (pool s : Finset I) (k : ℕ) (a b : I → ℝ) (A B : ℝ)
    (hB : 0 < B) (hb : ∀ i ∈ pool, 0 ≤ b i)
    (hs : s ⊆ pool) (hk : s.card ≤ k) :
    let score := fun t : Finset I => (A + ∑ i ∈ t, a i) / (B + ∑ i ∈ t, b i)
    let r := score s
    let weight := fun i => a i - r * b i
    (∀ t ⊆ pool, t.card ≤ k → score t ≤ r) ↔
    ∃ price : ℝ, 0 ≤ price ∧ (s.card < k → price = 0) ∧
      (∀ i ∈ s, price ≤ weight i) ∧ (∀ j ∈ pool \ s, weight j ≤ price) := by sorry

end MindUpload.MergeBudget
