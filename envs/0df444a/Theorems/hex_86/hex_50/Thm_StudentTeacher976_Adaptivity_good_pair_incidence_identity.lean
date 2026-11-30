-- Prove2me | Theorems.hex_86.hex_50.Thm_StudentTeacher976_Adaptivity_good_pair_incidence_identity
-- name    : StudentTeacher976.Adaptivity.good_pair_incidence_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:05:11.550339+00:00
-- url     : https://prove2.me/theorems/86508473-da48-4820-9788-9a06c899a0c4
-- title:
--   Exact good-pair incidence identity without choosing a good vertex
-- statement:
--   Let $U$ be a finite set, let $k\ge1$ be an integer, and let $G(S,x)$ be any predicate on a finite subset $S$ and a vertex $x$. Then
--
--   $$
--   \sum_{\substack{V\subseteq U\\|V|=k}}
--   \bigl|\{x\in V:G(V\setminus\{x\},x)\}\bigr|
--   =
--   \sum_{\substack{S\subseteq U\\|S|=k-1}}
--   \bigl|\{x\in U\setminus S:G(S,x)\}\bigr|.
--   $$
--
--   Every good incidence is counted once on each side. There is no assumption that a $k$-set has a good vertex, and no uniqueness hypothesis or selected vertex is needed.
--
--   For the good-pair predicate in Section3.1, this is the exact double-counting identity underlying the inequality after Claim3.1. Combining it with at least one good vertex in each $k$-set gives the source lower bound. It applies independently of how the predicate $G$ is defined.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, double-counting immediately after Claim3.1: good pairs indexed either by a k-element set and a good vertex or by a (k-1)-element reference set and its extensions. Exact abstract incidence identity underlying that inequality.

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.good_pair_incidence_identity {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0<k) (G : Finset α→α→Prop) :
    (∑ V∈U.powersetCard k,(V.filter fun x=>G (V.erase x) x).card)=
      ∑ S∈U.powersetCard (k-1),(U.filter fun x=>x∉S ∧ G S x).card := by sorry
