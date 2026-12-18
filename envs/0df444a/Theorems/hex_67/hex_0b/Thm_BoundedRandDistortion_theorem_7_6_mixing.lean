-- Prove2me | Theorems.hex_67.hex_0b.Thm_BoundedRandDistortion_theorem_7_6_mixing
-- name    : BoundedRandDistortion.theorem_7_6_mixing
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:16.010482+00:00
-- url     : https://prove2.me/theorems/670bf9ce-4cf7-51e7-a7a5-3d645040c3d8
-- title:
--   Theorem 7.6 (Mixing Theorem) — mixing RepApx Maximal and RepApx Pruned Lotteries gives distortion strictly below $3$
-- statement:
--   There are $\mu,\tilde\beta,\varepsilon_1,\varepsilon_2\in(0,1)$ with $\frac12+\tilde\beta\le1$, an integer $k\ge1$ and a constant $c<3$ such that, in every election (any $n\ge1$, any $m$), for every $\varepsilon_1^2$-RepApx Maximal Lottery $D_1$ and every outcome $D_2$ of $(\varepsilon_2,k,\frac12+\tilde\beta)$-RepApx Pruned Lotteries (every quasi-kernel and every RepApx Stable $k$-Lottery of the restricted election), the lottery $\mu D_1+(1-\mu)D_2$ of the rule "with probability $\mu$ run $D_1$, with probability $1-\mu$ run $D_2$" has metric distortion at most $c$.
--
--   Differences from the source:
--   - encoding: the rule achieves metric distortion strictly less than 3 → ∃ c < 3 bounding the distortion in every election and for every admissible choice of D₁, S and D₂; reason: the distortion of a rule is the supremum over elections; the nondeterministic steps of the rule are quantified universally
--   - reading: β̃ ∈ (0,1) → β̃ ∈ (0,1) and 1/2 + β̃ ≤ 1; reason: (ε, k, θ)-RepApx Pruned Lotteries are defined for θ ∈ (1/2, 1] (PDF 30); the existential is at least as strong
--   - encoding: elections with arbitrary finite voter and candidate sets → finite types V, C in the universe Type with V nonempty; reason: every finite election is isomorphic to one on such types
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Theorem 7.6, p. 36 (PDF 38)

import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Theorem 7.6 (Mixing Theorem, PDF p. 38). There are `μ, β̃, ε₁, ε₂ ∈ (0,1)` with
`1/2 + β̃ ≤ 1` (the pruning threshold range of Section 6), `k ∈ ℕ+` and a constant `c < 3` such
that the rule "with probability `μ` run an `ε₁²`-RepApx Maximal Lottery, with probability `1 − μ`
run an `(ε₂, k, 1/2 + β̃)`-RepApx Pruned Lottery" has metric distortion at most `c` in every
election and for every admissible choice of the two component lotteries (every RepApx Maximal
Lottery `D₁`, every quasi-kernel and every RepApx Stable `k`-Lottery of the restricted election
giving `D₂`). -/
theorem theorem_7_6_mixing :
    ∃ μ βt ε₁ ε₂ : ℝ, μ ∈ Set.Ioo (0 : ℝ) 1 ∧ βt ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 / 2 + βt ≤ 1 ∧
      ε₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ ε₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ c : ℝ, c < 3 ∧
        ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] (E : Election V C)
          (D₁ D₂ : C → ℝ), IsRepApxMaximalLottery E (ε₁ ^ 2) D₁ →
            IsRepApxPrunedLottery E ε₂ k (1 / 2 + βt) D₂ →
              LotteryDistortionAtMost E (fun j => μ * D₁ j + (1 - μ) * D₂ j) c := by sorry

end BoundedRandDistortion
