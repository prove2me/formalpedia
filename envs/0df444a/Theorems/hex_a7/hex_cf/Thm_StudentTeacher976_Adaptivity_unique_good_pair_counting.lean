-- Prove2me | Theorems.hex_a7.hex_cf.Thm_StudentTeacher976_Adaptivity_unique_good_pair_counting
-- name    : StudentTeacher976.Adaptivity.unique_good_pair_counting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:05:01.596146+00:00
-- url     : https://prove2.me/theorems/a7cf1efb-705c-5c31-b4df-8a82ba09c2b1
-- title:
--   Exact incidence count for uniquely selected good pairs
-- statement:
--   Let $U$ be a finite set, let $k\ge1$, and let $G(S,x)$ be a predicate. Suppose each $k$-element subset $V$ of $U$ has exactly one element $x\in V$ for which $G(V\setminus\{x\},x)$ holds. Then
--
--   $$
--   \binom{|U|}{k}=
--   \sum_{\substack{S\subseteq U\\|S|=k-1}}
--   \bigl|\{x\in U\setminus S:G(S,x)\}\bigr|.
--   $$
--
--   This is the exact-incidence form of the counting argument immediately following Claim 3.1. Selecting one of the good vertices of each set gives such a unique subrelation, so the identity also recovers the source's inequality for the full good-pair relation. The selection is finite and combinatorial; no efficient procedure for finding a good vertex is asserted. The statement also includes $k>|U|$, when both sides vanish.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section 3.1 p.20, counting paragraph immediately after Claim 3.1. Derived exact-incidence version with the additional unique-selection hypothesis stated explicitly; not a separately numbered assertion of the source.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.unique_good_pair_counting {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (G : Finset α → α → Prop)
    (hunique : ∀ V ⊆ U, V.card = k → ∃! x, x ∈ V ∧ G (V.erase x) x) :
    U.card.choose k = ∑ S ∈ U.powersetCard (k - 1),
      (U.filter fun x => x ∉ S ∧ G S x).card := by sorry
