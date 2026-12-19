-- Prove2me | Theorems.hex_51.hex_1b.Thm_ChoresWMMS_lemma_1_largest_group
-- name    : ChoresWMMS.lemma_1_largest_group
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:44:29.872756+00:00
-- url     : https://prove2.me/theorems/511bd11b-5f3c-5558-a25c-035691b9a1fb
-- title:
--   Lemma 1 proof: $L_1=0$, $L_r$ nondecreasing, and the largest $p$ with $L_p\le h-1$ exists
-- statement:
--   This shows that the index $p$ chosen at the start of the proof of Lemma 1 (Section 4.2) is well defined, and records the monotonicity of the thresholds behind it.
--
--   Let $(N,M,w,v)$ be a canonical instance with $k\ge1$ weight groups, and let
--   $$L_r=\frac{\sum_{j<r}W_j}{w_r}$$
--   be the thresholds of Section 4 ($W_j$ the total weight of group $G_j$, $w_r$ the weight of group $G_r$). Let $h\ge1$ be the index of the first unallocated item $e_h$. Then:
--
--   1. $L_1=0$;
--   2. the thresholds are nondecreasing: $L_a\le L_b$ for $1\le a\le b\le k$;
--   3. there is a largest group index $p\in\{1,\dots,k\}$ with $L_p\le h-1$. Precisely, $L_p\le h-1$; if $p<k$ then $L_{p+1}>h-1$; and every $q\le p$ also satisfies $L_q\le h-1$.
--
--   The paper writes: "Denote by $p$ the largest group index such that $L_p\le h-1$. By Claim 1, every agent $a_{i,j}$ in $G_1\cup\dots\cup G_p$ has value no greater than $w_i$ for item $e_h$". Item 3 shows that such a $p$ exists ($p\ge1$ because $L_1=0$). It also shows that $e_h$ lies beyond the threshold of every group $G_1,\dots,G_p$, which is the form in which Claim 1 is applied.
--
--   **Formalization Note** Groups are 1-based, $k$ is `numGroups I` and $L_r$ is `threshold I r`. Monotonicity is derived from the platform theorem `ChoresWMMS.claim_7_gamma_disjoint` ($L_{i+1}\ge2(L_i+n_i)$).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 10, proof of Lemma 1: 'Suppose that e_h is the first unallocated item. Denote by p the largest group index such that L_p <= h - 1. By Claim 1, every agent a_{i,j} in G_1 u ... u G_p has value no greater than w_i for item e_h'; L_1 = 0 and L_r defined on p. 9

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem lemma_1_largest_group {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (hk : 1 ≤ numGroups I) (h : ℕ) (hh : 1 ≤ h) :
    threshold I 1 = 0 ∧
    (∀ a b, 1 ≤ a → a ≤ b → b ≤ numGroups I → threshold I a ≤ threshold I b) ∧
    ∃ p, 1 ≤ p ∧ p ≤ numGroups I ∧ threshold I p ≤ ((h - 1 : ℕ) : ℝ) ∧
      (p < numGroups I → ((h - 1 : ℕ) : ℝ) < threshold I (p + 1)) ∧
      ∀ q, 1 ≤ q → q ≤ p → threshold I q ≤ ((h - 1 : ℕ) : ℝ) := by sorry

end ChoresWMMS
