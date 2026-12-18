-- Prove2me | Theorems.hex_d1.hex_6c.Thm_EFXBundleCaps_deepHall
-- name    : EFXBundleCaps.deepHall
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-17T00:26:14.235391+00:00
-- url     : https://prove2.me/theorems/d16cbc80-bd67-56a6-8bbe-36569fde272c
-- title:
--   Complete EFX with a variable bundle cap
-- statement:
--   Let $I,J$ be disjoint groups of $k,r\ge1$ agents and $G$ a set of $m$ goods. Valuations are real functions on bundles. Each agent in $I$ is monotone under inclusion. Each $j\in J$ has an exception set $L_j$ and satisfies $v_j(X)\le v_j(Y)$ whenever $|X|\le |Y\setminus L_j|$. For an integer $b\ge3$, let $\delta=1$ if $b\le r+2$ and $0$ otherwise. Assume $bk+(b-1)r-\delta\le m\le k+(b+1)r+b$. For each nonempty $U\subseteq J$, at most $(b-1)(r-|U|)$ goods belong to all $L_j$ with $j\in U$. Then there is a partition into labeled bundles, allowing empty parts, in which every agent weakly prefers its own bundle to every bundle after deletion of any one good, including a good of zero marginal value.
-- source:
--   Bundle caps and exceptional goods in envy-free allocation up to any good, manuscript, Theorem 1, p. 1

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Hall.Finite

open Finset

theorem EFXBundleCaps.deepHall {I J G : Type} [Fintype I] [Fintype J] [Fintype (I ⊕ J)] [Fintype G] [DecidableEq G]
    {b : ℕ} [Nonempty I] (v : I ⊕ J → Finset G → ℝ) (L : J → Finset G)
    (hm : ∀ i : I, Monotone (v (.inl i)))
    (hu : ∀ j : J, ∀ S T : Finset G, S.card ≤ (T \ L j).card → v (.inr j) S ≤ v (.inr j) T)
    (hall : ∀ S : Finset J, S.Nonempty →
      (b-1)*S.card + (univ.filter fun g => ∀ j ∈ S, g ∈ L j).card ≤ (b-1)*Fintype.card J)
    (hr : 0 < Fintype.card J) (hb : 3 ≤ b)
    (hl : b*Fintype.card I + (b-1)*Fintype.card J ≤ Fintype.card G +
      (if b ≤ Fintype.card J + 2 then 1 else 0))
    (hc : Fintype.card G ≤ Fintype.card I + (b+1)*Fintype.card J + b) :
    ∃ C : I ⊕ J → Finset G, (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ i j, ∀ g ∈ C j, v i ((C j).erase g) ≤ v i (C i)) ∧
    (univ \ univ.biUnion C) = ∅ := by sorry
