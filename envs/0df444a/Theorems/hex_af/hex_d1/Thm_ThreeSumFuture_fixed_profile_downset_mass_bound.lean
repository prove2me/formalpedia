-- Prove2me | Theorems.hex_af.hex_d1.Thm_ThreeSumFuture_fixed_profile_downset_mass_bound
-- name    : ThreeSumFuture.fixed_profile_downset_mass_bound
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:37:37.881418+00:00
-- url     : https://prove2.me/theorems/afd12db1-2d4a-581c-acfe-f0cd1244e74d
-- title:
--   Exact size bound for a fixed-profile convolution downset
-- statement:
--   Let $w$ be a nonnegative, order-reversing probability mass on a finite ordered alphabet, and let $Q$ be a finite class of words with common product mass $m$. If every word in a set $D$ lies coordinatewise below at least one word of $Q$, then
--   $$|D|m\leq 1.$$
--
--   For a type class of length $N$ and decreasing positive type distribution $\pi$, choose $w=\pi$. Each word of the type has mass $e^{-NH(\pi)}$, so the entire downward closure has size at most $e^{NH(\pi)}$. This bounds the number of states needed for a full coordinatewise transform restricted to the closure of a fixed 3SUM query type.
-- source:
--   Original lemma for the fixed-profile 3SUM convolution framework. Context: Jionghan Wang, A refined deterministic 3SUM bound with a certified weighted-cache optimization limit, PROOF.md §1, https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/PROOF.md

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open scoped BigOperators

theorem ThreeSumFuture.fixed_profile_downset_mass_bound {I A : Type} [Fintype I] [Fintype A] [Preorder A]
    (weight : A → ℝ) (hnonneg : ∀ a, 0 ≤ weight a)
    (hsum : ∑ a : A, weight a = 1) (hmono : Antitone weight)
    (profile : Finset (I → A)) (mass : ℝ)
    (hprofile : ∀ q ∈ profile, ∏ i : I, weight (q i) = mass)
    (downset : Finset (I → A))
    (hdownset : ∀ p ∈ downset, ∃ q ∈ profile, ∀ i : I, p i ≤ q i) :
    (downset.card : ℝ) * mass ≤ 1 := by sorry
