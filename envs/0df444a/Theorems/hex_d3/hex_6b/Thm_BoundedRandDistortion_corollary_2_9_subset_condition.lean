-- Prove2me | Theorems.hex_d3.hex_6b.Thm_BoundedRandDistortion_corollary_2_9_subset_condition
-- name    : BoundedRandDistortion.corollary_2_9_subset_condition
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:04.594901+00:00
-- url     : https://prove2.me/theorems/d36b6f17-5bb4-5f85-8c76-d1edfda37fa1
-- title:
--   Corollary 2.9 — subset condition for distortion at most $1+2\lambda$
-- statement:
--   Let $\lambda\ge0$. In every election and for every lottery $D=(p_j)$: if $\sum_{j\in J}s_{i^*\succ j}p_j\le\lambda(1-s_{i^*\succ J})$ for every candidate $i^*$ and every $J\subseteq C\setminus\{i^*\}$, then selecting from $D$ has metric distortion at most $1+2\lambda$.
--
--   Differences from the source:
--   - generalization: the condition for all preference profiles implies the distortion of f → per election: the condition in one election implies the distortion bound of D in that election; reason: applied to every election with D = f(E) this gives the printed statement
--   - reading: i* (the optimal candidate) in the condition → every candidate i*; reason: the rule does not know i*; in the proof i* is the arbitrary zero coordinate of the biased metric
--   - reading: λ unrestricted → 0 ≤ λ; reason: distortion is at least 1, as in Theorem 2.8
-- source:
--   arXiv:2602.08871v2, Corollary 2.9, p. 10 (PDF 12)

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Corollary 2.9 (PDF p. 12), stated election by election: for `λ ≥ 0`, if
`∑_{j∈J} s_{i*≻j} p_j ≤ λ (1 − s_{i*≻J})` for every candidate `i*` and every `J ⊆ C ∖ {i*}`,
then selecting from `D = (p_j)` has metric distortion at most `1 + 2λ`. -/
theorem corollary_2_9_subset_condition {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsLottery D) (lam : ℝ) (hlam : 0 ≤ lam)
    (h : ∀ istar : C, ∀ J : Finset C, istar ∉ J →
      ∑ j ∈ J, sPair E istar j * D j ≤ lam * (1 - sCandSet E istar J)) :
    LotteryDistortionAtMost E D (1 + 2 * lam) := by sorry

end BoundedRandDistortion
