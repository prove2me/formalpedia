-- Prove2me | Theorems.hex_b4.hex_32.Thm_StudentTeacher976_Adaptivity_good_pair_degree_bound
-- name    : StudentTeacher976.Adaptivity.good_pair_degree_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:35:11.712398+00:00
-- url     : https://prove2.me/theorems/b4321f52-69f7-5633-b594-21f86056b6d4
-- title:
--   Good-pair maximum-degree bound
-- statement:
--   Let $U$ be a finite set of cardinality $N$, and let $1\le k\le N$. Let $G(S,x)$ be a predicate on a subset and an element. Assume every $k$-element subset $V$ of $U$ contains an element $x$ satisfying $G(V\setminus\{x\},x)$. Define
--
--   $$
--   d_U(S)=|\{x\in U\setminus S:G(S,x)\}|.
--   $$
--
--   Then there is a subset $S\subseteq U$ with $|S|=k-1$ such that
--
--   $$
--   k\,d_U(S)\ge N-k+1.
--   $$
--
--   Equivalently, this set belongs to at least $(N-k+1)/k$ good pairs. This is the averaging bound in the unnumbered display immediately after Claim 3.1 on p.20. It is the step used to choose each part of the source's nonuniform advice cover. The positive-size case $k=1$ is included; the advice iteration stops before applying this lemma when fewer than $k$ elements remain.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p.20, unnumbered binomial-ratio display immediately after Claim 3.1 and preceding the advice iteration.

import Theorems.hex_e0.hex_5b.Thm_StudentTeacher976_Adaptivity_good_pair_counting_bound
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open scoped BigOperators Classical
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.good_pair_degree_bound {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (hku : k ≤ U.card)
    (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    ∃ S ⊆ U, S.card = k - 1 ∧
      U.card - k + 1 ≤ k * (U.filter fun x => x ∉ S ∧ G S x).card := by sorry
