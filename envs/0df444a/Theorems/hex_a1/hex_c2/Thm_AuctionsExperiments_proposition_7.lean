-- Prove2me | Theorems.hex_a1.hex_c2.Thm_AuctionsExperiments_proposition_7
-- name    : AuctionsExperiments.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:38.094396+00:00
-- url     : https://prove2.me/theorems/a1c21e58-50cf-5c88-8149-32cc7718bd96
-- title:
--   Proposition 7 — imperfect state observation: first-price is most accurate under affiliation
-- statement:
--   In the setting of Section 5.2 (buyers observe a common signal $\xi$ of $\theta$ and private signals $v_i$, i.i.d. given $\xi$), suppose that $(\theta,\xi,b_1,\dots,b_n)$ is affiliated under both a symmetric monotone equilibrium of the first-price auction and a symmetric monotone equilibrium of some standard auction $\psi$ (both jointly measurable in $(\xi,v)$). Then $G^{1st}$ is more accurate than $G^\psi$.
--
--   Differences from the source:
--   - reading: the joint distribution of (θ, ξ, v_1, …, v_n) admits a density; conditional on ξ the v_i are i.i.d. with density f_ξ → ImperfectObs: a Lebesgue density p(θ, ξ, v), with ∫ p dθ = g(ξ) ∏ f_ξ(v_i) for every (ξ, v); reason: a density version with the conditional-i.i.d. factorization everywhere exists whenever it holds almost everywhere
--   - encoding: states θ ∈ Θ and conditional laws given θ → S.Θ = states with 0 < marginal density < ∞; G_θ = conditional law of bidder 1’s bid computed from p; reason: conditional laws are only defined there
--   - encoding: bidding functions b_ξ(v_i) → hypotheses that (ξ, v) ↦ b_ξ(v) is jointly measurable; reason: the bid distributions G_θ and the joint law of bids are only defined for a measurable selection
--   - reading: “affiliated” (Milgrom–Weber) → Affiliated: an MTP₂ density with respect to a product of σ-finite measures on the coordinates; reason: bids need not have Lebesgue densities; with Lebesgue reference measures this is Milgrom–Weber affiliation
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
-- source:
--   arXiv:2609.21168v1, Proposition 7, p. 26

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation
import Definitions.hex_81.hex_88.Def_AuctionsExperiments_ImperfectObs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 7 (arXiv:2609.21168v1, p. 26). In the setting of Section 5.2, suppose
`(θ, ξ, b_1, …, b_n)` is affiliated under both the first-price auction and some standard auction
`ψ` (for symmetric monotone equilibria `β₁`, `β`, jointly measurable in `(ξ, v)`). Then `G^1st`
is more accurate than `G^ψ`. -/
theorem proposition_7 (n : ℕ) [NeZero n] (hn : 2 ≤ n) (S : ImperfectObs n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ) (tb₁ tb : TieBreak n)
    (β₁ β : ℝ → ℝ → ℝ) (h₁ : S.IsEq (kthPrice n 1) tb₁ β₁) (h : S.IsEq ψ tb β)
    (hmeas₁ : Measurable (fun z : ℝ × ℝ => β₁ z.1 z.2))
    (hmeas : Measurable (fun z : ℝ × ℝ => β z.1 z.2))
    (haff₁ : Affiliated (S.jointBids β₁)) (haff : Affiliated (S.jointBids β)) :
    MoreAccurate S.Θ (S.bidLaw β₁) (S.bidLaw β) := by sorry

end AuctionsExperiments
