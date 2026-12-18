-- Prove2me | Theorems.hex_64.hex_aa.Thm_BlackBoxContracts_proposition_6_1
-- name    : BlackBoxContracts.proposition_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:28.209251+00:00
-- url     : https://prove2.me/theorems/64aa0d1b-ca69-5b47-8e47-9024f47b39c7
-- title:
--   Proposition 6.1 (General Rewards) (corrected: supermodular with j ∉ S') — four binary agents: best PNE utility 0, an MNE with positive utility
-- statement:
--   The binary-action instance of the proof (four agents, the monotone closure of $f(\{1,2\})=2$, $f(\{1,3\})=f(\{2,4\})=1$, $f(\{1,2,3\})=f(\{1,2,4\})=\phi+1$, costs $1,1,0,0$) has a non-negative, normalized, monotone reward that is neither subadditive nor supermodular; every PNE under every contract gives the principal utility $\le0$; and under the contract $(\frac4{5\phi},\frac4{5\phi},0,0)$ the product distribution in which agents 1, 2 act with probability 1 and agents 3, 4 independently with probability $1-\phi/2$ is an MNE with positive principal utility.
--
--   Differences from the source:
--   - correction: supermodular: f(j | S) ≤ f(j | S') for S ⊆ S' and any j ∈ A (p. 12) → the same inequality for every j ∉ S' (IsSupermodular); reason: with j ∈ S' ∖ S the printed version forces f(j | S) ≤ 0, so a monotone f would be constant; Table 5 (p. 23), which the paper calls supermodular, violates it (f(2 | ∅) = 1 > f(2 | {1,2}) = 0); j ∉ S' is the standard definition the proofs use (p. 21: f(i | S ∖ {i}) ≤ f(i | S' ∖ {i}))
--   - reading: the gap between the best MNE and the best PNE is unbounded → every PNE under every contract has principal utility ≤ 0, while some MNE under some contract has positive principal utility; reason: this is what the proof shows; the ratio is then infinite, and no division by a zero best-PNE value is needed
--   - reading: the proposition's sentence does not say that f is neither subadditive nor supermodular → ¬ subadditive and ¬ supermodular are conjuncts; reason: the section introduction (p. 23), the proof (p. 24) and the introduction (p. 6) state it; it is what separates this instance from Sections 4–5
--   - generalization: there exists an instance → the proof's instance (monotone closure, costs 1, 1, 0, 0), named explicitly, with all claimed properties; reason: a statement about the named instance implies the existence statement
--   - encoding: agents 1, 2, 3, 4 → Fin 4 (index k − 1), owner = id; reason: relabeling
-- source:
--   arXiv:2511.19358v1, Proposition 6.1 (General Rewards), p. 24

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Proposition 6.1 (General Rewards)** (arXiv:2511.19358v1, pp. 24–25). There exists a
binary-action instance in which the gap between the principal's utility under the best MNE and under
the best PNE is unbounded.

The instance of the proof (four agents with one action each; the monotone closure of
`f({1,2}) = 2`, `f({1,3}) = f({2,4}) = 1`, `f({1,2,3}) = f({1,2,4}) = ϕ + 1`; costs `1, 1, 0, 0`;
agent `k` of the paper is `k − 1`): its reward is non-negative, normalized and monotone, neither
subadditive nor supermodular, and its costs are non-negative; every PNE under every contract gives
the principal utility at most `0`; and under the contract `α = (4/(5ϕ), 4/(5ϕ), 0, 0)` the product
distribution in which agents `1, 2` act with probability `1` and agents `3, 4` independently with
probability `1 − ϕ/2` is a mixed Nash equilibrium with positive principal utility. -/
theorem proposition_6_1 :
    IsNonneg goldenReward ∧ IsNormalized goldenReward ∧ IsMonotone goldenReward ∧
    ¬ IsSubadditive goldenReward ∧ ¬ IsSupermodular goldenReward ∧ (∀ j, 0 ≤ goldenCost j) ∧
    (∀ (α : Fin 4 → ℝ) (S : Finset (Fin 4)), IsContract α → goldenModel.IsPNE α S →
      goldenModel.principalUtil α S ≤ 0) ∧
    IsContract (![4 / (5 * Real.goldenRatio), 4 / (5 * Real.goldenRatio), 0, 0] : Fin 4 → ℝ) ∧
    ∃ D : PMF (Finset (Fin 4)),
      (∀ S, D S = ENNReal.ofReal
        (if (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S then
          (if (2 : Fin 4) ∈ S then 1 - Real.goldenRatio / 2 else Real.goldenRatio / 2) *
            (if (3 : Fin 4) ∈ S then 1 - Real.goldenRatio / 2 else Real.goldenRatio / 2)
        else 0)) ∧
      goldenModel.IsMNE ![4 / (5 * Real.goldenRatio), 4 / (5 * Real.goldenRatio), 0, 0] D ∧
      0 < goldenModel.principalUtilD ![4 / (5 * Real.goldenRatio), 4 / (5 * Real.goldenRatio), 0, 0] D := by sorry

end BlackBoxContracts
