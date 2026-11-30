-- Prove2me | Theorems.hex_65.hex_06.Thm_StudentTeacher976_Adaptivity_greedy_affine_residual_cover
-- name    : StudentTeacher976.Adaptivity.greedy_affine_residual_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:25:15.55307+00:00
-- url     : https://prove2.me/theorems/6506d304-820d-56cf-8f29-8c706c3a906a
-- title:
--   Greedy residual cover from affine progress
-- statement:
--   Let $U$ be a finite universe with at most $2^n$ elements, and let $k\ge1$. Let $\mathcal A$ be a type of covering actions, each designated legal or illegal. For an action $a$, write $G(a,x)$ for the assertion that it covers $x$.
--
--   Assume that every residual set $V\subseteq U$ with at least $k$ elements admits a legal action $a$ such that
--
--   $$
--   k\,\bigl|V\setminus\{x\in V:G(a,x)\}\bigr|
--   \le (k-1)|V|+(k-1).
--   $$
--
--   Then there is a list $A$ of legal actions and a residual set $R\subseteq U$ satisfying
--
--   $$
--   |A|\le\max\{1,(k-1)n\},\qquad |R|<k,
--   $$
--
--   such that every $x\in U$ either belongs to $R$ or is covered by an action in $A$.
--
--   This isolates the combinatorial iteration in the source's advice-cover construction from the separate good-pair counting argument. The actions may be arbitrary objects; in the mission application they are retained sets of $k-1$ positive inputs. No efficient procedure for choosing the cover is asserted, as the cover is used as advice.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp.20–21: recursive construction of U_i and S_i from good-pair density, and advice set preceding Algorithm 1. Generalization of the same finite greedy iteration to arbitrary legal covering actions, using the sharper proved stopping estimate; not a verbatim numbered statement.

import Theorems.hex_0a.hex_3e.Thm_StudentTeacher976_Adaptivity_short_good_pair_iteration_bound
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.greedy_affine_residual_cover {α β : Type*} [DecidableEq α]
    (U : Finset α) (n k : ℕ) (hk : 0 < k) (hU : U.card ≤ 2 ^ n)
    (G : β → α → Prop) [∀ a, DecidablePred (G a)] (legal : β → Prop)
    (hprogress : ∀ V ⊆ U, k ≤ V.card → ∃ a : β, legal a ∧
      k * (V \ V.filter (G a)).card ≤ (k - 1) * V.card + (k - 1)) :
    ∃ A : List β, ∃ R : Finset α,
      A.length ≤ max 1 ((k - 1) * n) ∧
      (∀ a ∈ A, legal a) ∧ R ⊆ U ∧ R.card < k ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ a ∈ A, G a x := by sorry
