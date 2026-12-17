-- Prove2me | Theorems.hex_4a.hex_71.Thm_MultiunitProphetEVT_lemma_B_1
-- name    : MultiunitProphetEVT.lemma_B_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:59.737133+00:00
-- url     : https://prove2.me/theorems/4a710f9e-241d-55bc-8968-57dd78aadaef
-- title:
--   Lemma B.1 — closed form of $w_k$ ((40) and (41))
-- statement:
--   Let $\gamma\in(0,1)$ and $\{w_k\}$ as in (14) = (37). Then for every $k\ge2$
--   $$w_k=\frac{\Gamma(k+1)\Gamma(2+\gamma)}{\Gamma(k+1+\gamma)}w_1+\frac1{1-\gamma}\frac{\Gamma(k+1)}{\Gamma(k+1+\gamma)}\sum_{r=2}^k\frac{\Gamma(r+\gamma)}{\Gamma(r+1)}r^{1-\gamma},\tag{40}$$
--   the first term of (40) equals $\frac1{1-\gamma}\frac{\Gamma(k+1)}{\Gamma(k+1+\gamma)}\Gamma(1+\gamma)$, and hence for every $k\ge1$
--   $$w_k=\frac1{1-\gamma}\frac{\Gamma(k+1)}{\Gamma(k+1+\gamma)}\sum_{r=1}^k\frac{\Gamma(r+\gamma)}{\Gamma(r+1)}r^{1-\gamma}.\tag{41}$$
--
--   Differences from the source: none.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma B.1, p. A5 (PDF 24)

import Mathlib
import Definitions.hex_ad.hex_20.Def_MultiunitProphetEVT_WSeq

namespace MultiunitProphetEVT

open Set

/-- **Lemma B.1** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Lemma B.1, p. A5 (PDF 24)). Let `γ ∈ (0, 1)` and define `{w_k}`
by `w_1 = (1 − γ²)^{−1}` and (37) (= (14)). Then for every `k ≥ 2`,
`w_k = Γ(k+1)Γ(2+γ)/Γ(k+1+γ) · w_1 + 1/(1−γ) · Γ(k+1)/Γ(k+1+γ) · ∑_{r=2}^k Γ(r+γ)/Γ(r+1) · r^{1−γ}`
(40); the first term of (40) equals `1/(1−γ) · Γ(k+1)/Γ(k+1+γ) · Γ(1+γ)`; hence for every
`k ≥ 1`, `w_k = 1/(1−γ) · Γ(k+1)/Γ(k+1+γ) · ∑_{r=1}^k Γ(r+γ)/Γ(r+1) · r^{1−γ}` (41).

**Formalization Note.** `wSeq γ` is (14) = (37). All three displayed claims are stated: (40) for
`k ≥ 2`, the identity of its first term (for the same `k`), and (41) for `k ≥ 1`. -/
theorem lemma_B_1 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    (∀ k : ℕ, 2 ≤ k →
      wSeq γ k = Real.Gamma ((k : ℝ) + 1) * Real.Gamma (2 + γ) / Real.Gamma ((k : ℝ) + 1 + γ) *
          wSeq γ 1 +
        1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
          ∑ r ∈ Finset.Icc 2 k,
            Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ)) ∧
    (∀ k : ℕ, 2 ≤ k →
      Real.Gamma ((k : ℝ) + 1) * Real.Gamma (2 + γ) / Real.Gamma ((k : ℝ) + 1 + γ) * wSeq γ 1 =
        1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
          Real.Gamma (1 + γ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      wSeq γ k = 1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
        ∑ r ∈ Finset.Icc 1 k,
          Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ)) := by sorry

end MultiunitProphetEVT
