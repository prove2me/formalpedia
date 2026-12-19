-- Prove2me | Theorems.hex_d4.hex_6b.Thm_LogUtilityMarketMaker_lemma_A_2
-- name    : LogUtilityMarketMaker.lemma_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:08.42891+00:00
-- url     : https://prove2.me/theorems/d46b6110-5517-5de8-aa9b-9867d2aa509e
-- title:
--   Lemma A.2 — $U'\le 2^{c+1}L'$ for the bin weights
-- statement:
--   Let $w$ be positive weights on $2^n$ outcomes ordered so that $w(\omega_j)\ge w(\omega_{j+1})$, and $b_i=w(\omega_{2^i})$. For every $c\in\mathbb N$, with
--   $$L'=b_0+\sum_{i=0}^{n-1}b_{\min\{i+c+1,n\}}2^i,\qquad U'=b_0+\sum_{i=0}^{n-1}b_{\max\{i,0\}}2^i,$$
--   we have $U'\le 2^{c+1}L'$.
--
--   Differences from the source:
--   - generalization: c ≥ 2 (the surrounding Lemmas A.1, A.3) → every c ∈ ℕ; reason: Lemma A.2 states no condition on c and holds for all c ≥ 0; c ≥ 2 is a special case
--   - encoding: b_{max{i,0}}, the ordering ω₁, …, ω_{2ⁿ} with w(ω_j) ≥ w(ω_{j+1}) → b_i, an equivalence Fin (2ⁿ) ≃ Ω along which w is antitone; reason: max{i,0} = i for natural i; adjacent comparisons are equivalent to antitonicity
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Lemma A.2, PDF p. 10

import Mathlib
import Definitions.hex_7f.hex_61.Def_LogUtilityMarketMaker_SortedWeights

namespace LogUtilityMarketMaker

open Finset

/-- arXiv:2510.12952v1, Lemma A.2 (PDF p. 10): for positive weights sorted nonincreasingly along
`ω₁, …, ω_{2ⁿ}` and `b_i = w(ω_{2^i})`, every `c ∈ ℕ` satisfies `U′ ≤ 2^{c+1} L′`, where
`L′ = b₀ + Σ_{i=0}^{n−1} b_{min{i+c+1,n}} 2^i` and `U′ = b₀ + Σ_{i=0}^{n−1} b_{max{i,0}} 2^i`. -/
theorem lemma_A_2 {Ω : Type*} (n c : ℕ) (w : Ω → ℝ) (hw : ∀ ω, 0 < w ω) (e : Fin (2 ^ n) ≃ Ω)
    (hsorted : Antitone (w ∘ e)) :
    binWeight w e 0 + ∑ i ∈ range n, binWeight w e i * 2 ^ i ≤
      2 ^ (c + 1) *
        (binWeight w e 0 + ∑ i ∈ range n, binWeight w e (min (i + c + 1) n) * 2 ^ i) := by sorry

end LogUtilityMarketMaker
