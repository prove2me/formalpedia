-- Prove2me | Theorems.hex_a1.hex_e3.Thm_StudentTeacher976_Adaptivity_greedy_deficit_residual_cover
-- name    : StudentTeacher976.Adaptivity.greedy_deficit_residual_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:21:49.500712+00:00
-- url     : https://prove2.me/theorems/a1e36062-199a-5b6d-b3be-a5da656896cd
-- title:
--   Greedy residual cover from deficit-sensitive affine progress
-- statement:
--   Let $U$ be a finite set with $|U|\le2^n$. Fix integers $1\le d\le k$ and $b\ge0$. Let $\mathcal A$ be a type of cover actions, each with a legality predicate and a predicate $G(a,x)$ specifying which vertices it covers.
--
--   Assume every residual subset $V\subseteq U$ with $|V|>b$ admits a legal action $a$ such that
--
--   $$
--   k\,|V\setminus\{x\in V:G(a,x)\}|
--   \le(k-d)|V|+db.
--   $$
--
--   Then there are a finite list $A$ of legal actions and a residual set $R\subseteq U$ satisfying
--
--   $$
--   \begin{gathered}
--   |A|\le\left(\left\lfloor\frac{k-d}{d}\right\rfloor+1\right)(n+1),\qquad |R|\le b,\\
--   \forall x\in U,\quad x\in R\ \lor\ \exists a\in A\;G(a,x).
--   \end{gathered}
--   $$
--
--   The action list is an existence statement; no efficient choice procedure is asserted. This generalizes the greedy advice-cover construction on p.20. The source uses $d=1$, $b=k-1$, and actions given by legal reference sets.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, recursive construction of U_j,S_j and geometric control of residual sizes. Derived generalization of the source greedy construction to arbitrary legal cover actions, contraction deficit d, and residual threshold b.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.greedy_deficit_residual_cover {α β : Type*} [DecidableEq α]
    (U : Finset α) (n k d b : ℕ) (hk : 0 < k) (hd : 0<d) (hdk : d≤k) (hU : U.card ≤ 2 ^ n)
    (G : β → α → Prop) [∀ a, DecidablePred (G a)] (legal : β → Prop)
    (hprogress : ∀ V ⊆ U, b < V.card → ∃ a : β, legal a ∧
      k * (V \ V.filter (G a)).card ≤ (k - d) * V.card + d*b) :
    ∃ A : List β, ∃ R : Finset α,
      A.length ≤ ((k-d)/d+1)*(n+1) ∧
      (∀ a ∈ A, legal a) ∧ R ⊆ U ∧ R.card ≤ b ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ a ∈ A, G a x := by sorry
