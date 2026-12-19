-- Prove2me | Theorems.hex_d0.hex_bc.Thm_BoundedRandDistortion_lemma_6_3_regular_distortion
-- name    : BoundedRandDistortion.lemma_6_3_regular_distortion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:51.96081+00:00
-- url     : https://prove2.me/theorems/d0bcfa07-f01b-5dc1-a1d8-a49b83a6512f
-- title:
--   Lemma 6.3 — RepApx Stable $k$-Lotteries on $\theta$-regular profiles have distortion at most $1+2\lambda$
-- statement:
--   Let the profile be $\theta$-regular with $\theta\le1$, let $\varepsilon\in(0,1)$ and let $k\ge7$ be an integer with $\frac1{k+1}+\varepsilon\le\frac2k$. Every $\varepsilon$-RepApx Stable $k$-Lottery over the candidates has metric distortion at most $1+2\lambda$ for every $\lambda$ satisfying the constraints of Claim A.1; and the smallest such $\lambda$ is $\lambda(\theta,k,\varepsilon)$ when $\theta<1$.
--
--   Differences from the source:
--   - reading: θ and ε not restated in the lemma → θ ≤ 1 (θ > 1/2 follows from θ-regularity) and ε ∈ (0,1); reason: the ranges of the RepApx Pruned Lotteries box (PDF 30) in which the lemma is stated and used
--   - encoding: constraint for all p ∈ [0,1], with p^{−k} = +∞ at p = 0 → 0 ≤ λ and the constraint for all p ∈ (0,1]; reason: same feasible set
--   - encoding: "in particular, the smallest λ is λ(θ,k,ε)" for θ ∈ (1/2,1] → that clause for θ < 1; reason: at θ = 1 the formula is undefined (+∞) and no λ is feasible; the first clause is kept for θ = 1
-- source:
--   arXiv:2602.08871v2, Lemma 6.3, p. 28 (PDF 30)

import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 6.3 (PDF p. 30). Given a `θ`-regular profile (`θ ≤ 1`), `ε ∈ (0,1)` and an integer
`k ≥ 7` with `1/(k+1) + ε ≤ 2/k`, an `ε`-RepApx Stable `k`-Lottery over the candidates has
metric distortion at most `1 + 2λ` for every `λ` satisfying the constraints of Claim A.1; and the
smallest such `λ` is `λ(θ, k, ε)` (for `θ < 1`; at `θ = 1` no `λ` is feasible and the formula
divides by zero). -/
theorem lemma_6_3_regular_distortion {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (θ : ℝ) (hreg : IsRegular E θ) (hθ1 : θ ≤ 1)
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ))
    (D : C → ℝ) (hD : IsRepApxStableKLottery E k ε D) :
    (∀ l : ℝ, IsFeasibleLambda θ k ε l → LotteryDistortionAtMost E D (1 + 2 * l)) ∧
      (θ < 1 → IsLeast {l : ℝ | IsFeasibleLambda θ k ε l} (lam θ k ε)) := by sorry

end BoundedRandDistortion
