-- Prove2me | Theorems.hex_d6.hex_f4.Thm_BoundedRandDistortion_lemma_7_5_consistent_pruned
-- name    : BoundedRandDistortion.lemma_7_5_consistent_pruned
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:51.954569+00:00
-- url     : https://prove2.me/theorems/d6f4b269-6ff1-590a-9786-78deb8cc59c3
-- title:
--   Lemma 7.5 — on consistent biased metrics, RepApx Pruned Lotteries have distortion at most $(1+2\lambda)(1+4\alpha)$
-- statement:
--   Let $\alpha\ge0$, $\tilde\beta\in(0,\frac12)$, $\varepsilon\in(0,1)$ and let $k\ge7$ be an integer with $\frac1{k+1}+\varepsilon\le\frac2k$. For every strongly $(\alpha,\frac12+\tilde\beta)$-consistent biased metric and every outcome $D$ of $(\varepsilon,k,\frac12+\tilde\beta)$-RepApx Pruned Lotteries: $\sum_jD(j)\mathrm{SC}(j)\le(1+2\lambda(\frac12+\tilde\beta,k,\varepsilon))(1+4\alpha)\,\mathrm{SC}(i^*)$.
--
--   Differences from the source:
--   - reading: α, β̃ unrestricted → 0 ≤ α and 0 < β̃; reason: Section 7 treats α as a nonnegative parameter; β̃ > 0 because the pruning threshold 1/2 + β̃ lies in (1/2, 1] (PDF 30)
--   - encoding: θ = 1/2 + β̃ ∈ (1/2, 1] → β̃ < 1/2, i.e. θ ∈ (1/2, 1); reason: at θ = 1 the bound contains θ/(1−θ) = +∞; only this undefined case is excluded
--   - encoding: metric distortion at most c (for the given biased metric) → ∑_j D(j) SC(j) ≤ c · SC(i*) for the biased social costs; reason: as in Lemma 7.3
-- source:
--   arXiv:2602.08871v2, Lemma 7.5, p. 34 (PDF 36)

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent
import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 7.5 (PDF p. 36). Let `α ≥ 0`, `β̃ ∈ (0, 1/2)`, `ε ∈ (0,1)` and an integer `k ≥ 7` with
`1/(k+1) + ε ≤ 2/k`. On a strongly `(α, 1/2 + β̃)`-consistent biased metric, every outcome `D`
of `(ε, k, 1/2 + β̃)`-RepApx Pruned Lotteries satisfies
`∑_j D(j) SC(j) ≤ (1 + 2λ(1/2 + β̃, k, ε)) (1 + 4α) SC(i*)`. -/
theorem lemma_7_5_consistent_pruned {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α βt : ℝ) (hα : 0 ≤ α) (hβ0 : 0 < βt)
    (hβ1 : βt < 1 / 2) (hB : IsStronglyConsistent E B α (1 / 2 + βt))
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ)) (D : C → ℝ)
    (hD : IsRepApxPrunedLottery E ε k (1 / 2 + βt) D) :
    BiasedDistortionAtMost E B D ((1 + 2 * lam (1 / 2 + βt) k ε) * (1 + 4 * α)) := by sorry

end BoundedRandDistortion
