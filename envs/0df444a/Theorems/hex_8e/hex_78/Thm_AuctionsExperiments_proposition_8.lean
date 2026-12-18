-- Prove2me | Theorems.hex_8e.hex_78.Thm_AuctionsExperiments_proposition_8
-- name    : AuctionsExperiments.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:19.489538+00:00
-- url     : https://prove2.me/theorems/8e7872dd-8201-597e-be55-d72aa49fb3c4
-- title:
--   Proposition 8 — correlated values: G^1st ≻ G^2nd when second-price bids are affiliated with θ
-- statement:
--   In the correlated-value setting of Section 5.3, for symmetric monotone equilibria of the first-price and second-price auctions (the latter jointly measurable in $(\theta,v)$): if $(\theta,b^{2nd}_\theta(v_1),\dots,b^{2nd}_\theta(v_n))$ is affiliated, then $G^{1st}$ is more accurate than $G^{2nd}$.
--
--   Differences from the source:
--   - reading: (θ, v) admits a density and is affiliated; given θ, v exchangeable with a continuously differentiable joint density strictly positive on its support I_θ^n → CorrelatedValues: Lebesgue density p(θ, v), MTP₂, exchangeable, positive on I_θ^n and zero off it on the state set Θ (positive finite marginal), C¹ on I_θ^n, finite; reason: the paper’s assumptions; conditional laws given θ are only defined on Θ
--   - encoding: u continuously differentiable with ∂₁u ≥ κ > 0 → ContDiff ℝ 1 u on ℝ^n and κ ≤ fderiv u w e₀ on ℝ^n_+; reason: a C¹ function on the closed orthant extends to a C¹ function on ℝ^n
--   - encoding: expected payoff conditional on v_i = v → payoff integrals under the normalized conditional density of v_{−i} given (θ, v_i = v); reason: the conditional expectation of the paper
--   - encoding: bidding functions b^2nd_θ(v_i) → hypothesis that (θ, v) ↦ b_θ(v) is jointly measurable; reason: the joint law of (θ, bids) is only defined for a measurable selection
--   - reading: “affiliated” (Milgrom–Weber) → Affiliated: an MTP₂ density with respect to a product of σ-finite measures on the coordinates; reason: bids need not have Lebesgue densities
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
-- source:
--   arXiv:2609.21168v1, Proposition 8, p. 27

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation
import Definitions.hex_9d.hex_97.Def_AuctionsExperiments_Interdep
import Definitions.hex_34.hex_31.Def_AuctionsExperiments_Correlated

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 8 (arXiv:2609.21168v1, p. 27). In the correlated-value setting of Section 5.3,
for symmetric monotone equilibria `β₁` of the first-price and `β₂` of the second-price auction
(`β₂` jointly measurable in `(θ, v)`), if `(θ, b^2nd_θ(v_1), …, b^2nd_θ(v_n))` is affiliated, then
`G^1st` is more accurate than `G^2nd`. -/
theorem proposition_8 (n : ℕ) [NeZero n] (hn : 2 ≤ n) (C : CorrelatedValues n)
    (tb₁ tb₂ : TieBreak n) (β₁ β₂ : ℝ → ℝ → ℝ) (h₁ : C.IsEq (kthPrice n 1) tb₁ β₁)
    (h₂ : C.IsEq (kthPrice n 2) tb₂ β₂) (hmeas₂ : Measurable (fun z : ℝ × ℝ => β₂ z.1 z.2))
    (haff : Affiliated (C.jointBids β₂)) :
    MoreAccurate C.Θ (C.bidLaw β₁) (C.bidLaw β₂) := by sorry

end AuctionsExperiments
