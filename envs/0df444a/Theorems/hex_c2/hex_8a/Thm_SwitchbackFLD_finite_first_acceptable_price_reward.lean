-- Prove2me | Theorems.hex_c2.hex_8a.Thm_SwitchbackFLD_finite_first_acceptable_price_reward
-- name    : SwitchbackFLD.finite_first_acceptable_price_reward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:43:15.42667+00:00
-- url     : https://prove2.me/theorems/c28a5277-6ee3-5fda-91aa-aed8a7fc6491
-- title:
--   Expected reward from the first acceptable price before the horizon
-- statement:
--   For a finite price grid, let $q$ be the normalized price weights, $A$ a fixed acceptance set, and $w_i$ the payoff on accepting price $i$. Write $r=\sum_{i\notin A}q_i$. A buyer skips the first $s$ dates and receives a reward only for the first acceptable draw among the remaining dates through $T$. Its weighted path sum is
--   $$
--   \left(\sum_{i\in A}q_iw_i\right)\sum_{h=0}^{(T-s)_+-1} r^h.
--   $$
--
--   For probability weights this is the expected sales reconstruction contribution of one threshold-policy buyer, with the end-of-horizon truncation explicit.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix D.2 pp. 41–42, eventual-purchase accounting for Lemma 4, finite-horizon version.

import Mathlib
open Finset

theorem SwitchbackFLD.finite_first_acceptable_price_reward {α : Type*} [Fintype α] [DecidableEq α] (q : α → ℝ) (hs : ∑ i,q i=1)
    (w : α → ℝ) (A : Finset α) (T s : ℕ) :
    (∑ j : Fin T → α, (∏ k,q (j k)) *
      ∑ t : Fin T, (if s ≤ t.val ∧ j t ∈ A ∧ ∀ k : Fin T, s ≤ k.val → k<t → j k∉A then w (j t) else 0)) =
      (∑ i ∈ A,q i*w i) * ∑ h ∈ range (T-s), (∑ i ∈ univ \ A,q i)^h := by sorry
