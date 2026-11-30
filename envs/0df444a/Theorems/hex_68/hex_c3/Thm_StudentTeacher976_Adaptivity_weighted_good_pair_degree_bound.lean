-- Prove2me | Theorems.hex_68.hex_c3.Thm_StudentTeacher976_Adaptivity_weighted_good_pair_degree_bound
-- name    : StudentTeacher976.Adaptivity.weighted_good_pair_degree_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:08:01.15624+00:00
-- url     : https://prove2.me/theorems/68c37e0d-8384-4712-99a2-e84724cc39a4
-- title:
--   Weighted averaging of all good-vertex credits into a reference-set degree
-- statement:
--   Let $U$ be a finite set and let $1\le k\le |U|$. Let $G(S,x)$ be an arbitrary good-pair predicate. Assign a nonnegative integer credit $c(V)$ to each $k$-subset $V$ of $U$, such that
--
--   $$
--   c(V)\le\bigl|\{x\in V:G(V\setminus\{x\},x)\}\bigr|.
--   $$
--
--   Then some $(k-1)$-subset $S$ of $U$ satisfies
--
--   $$
--   \sum_{\substack{V\subseteq U\\|V|=k}}c(V)
--   \le
--   \binom{|U|}{k-1}\,
--   \bigl|\{x\in U\setminus S:G(S,x)\}\bigr|.
--   $$
--
--   This is the weighted averaging form of the degree estimate after Claim3.1. Taking credit one recovers the source bound whenever each $k$-set has a good vertex. Taking the full good-vertex count retains every incidence; for the actual fixed-teacher game this count is $k$ minus its trace length.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, double-counting and averaging after Claim3.1. Derived weighted form of that averaging step, allowing any credit bounded by the number of good vertices of a k-set.

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.weighted_good_pair_degree_bound {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0<k) (hku : k≤U.card) (G : Finset α→α→Prop)
    (credit : Finset α→ℕ)
    (hc : ∀V⊆U,V.card=k → credit V≤(V.filter fun x=>G (V.erase x) x).card) :
    ∃S⊆U,S.card=k-1 ∧
      (∑V∈U.powersetCard k,credit V)≤
        U.card.choose (k-1)*(U.filter fun x=>x∉S ∧ G S x).card := by sorry
