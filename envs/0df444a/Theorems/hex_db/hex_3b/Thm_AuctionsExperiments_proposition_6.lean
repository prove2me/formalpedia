-- Prove2me | Theorems.hex_db.hex_3b.Thm_AuctionsExperiments_proposition_6
-- name    : AuctionsExperiments.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:09.525336+00:00
-- url     : https://prove2.me/theorems/db3b5921-6949-5a2e-961e-bbc3e7b02b92
-- title:
--   Proposition 6 — interdependent values: first-price is most accurate; second-price beats truthful VCG bids
-- statement:
--   In the interdependent-value setting of Section 5.1 (types i.i.d. $F_\theta$ given $\theta$ with the assumptions of Section 2, valuation $u(v_i,v_{-i})$ continuous, strictly increasing in $v_i$, increasing and symmetric in $v_{-i}$, $n\ge2$): (1) for every standard auction $\psi$ and all symmetric monotone equilibria, $G^{1st}$ is more accurate than $G^\psi$ provided $(G^\psi_\theta)$ satisfies the MLRP; (2) $G^{2nd}$ is more accurate than $G^{vcg}$, the distributions of the truthful bids $b^{vcg}_\theta(v)=v$ (i.e. $F_\theta$).
--
--   Differences from the source:
--   - generalization: G^vcg: the truthful equilibrium of the VCG mechanism, which exists under the single-crossing condition of footnote 27 → G^vcg is the law of the truthful bids b(v) = v for every valuation u, single crossing not assumed; reason: the comparison involves only the truthful bid distribution F_θ; under footnote 27 it is the VCG equilibrium distribution, so the source statement is a special case
--   - encoding: u(v_i, v_{−i}) with u : ℝ_+ × ℝ_+^{n−1} → ℝ_+ → Valuation: u on ℝ^n with own type at coordinate 0, symmetric in the other coordinates; bidder i’s value u(w ∘ swap 0 i); [NeZero n]; reason: the same functions; avoids Fin (n−1)
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Proposition 6, p. 25

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_9d.hex_97.Def_AuctionsExperiments_Interdep

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 6 (arXiv:2609.21168v1, p. 25). Interdependent values `u(v_i, v_{-i})` with types
i.i.d. `F_θ` given `θ` (Section 5.1). (1) For any standard auction `ψ`, `G^1st` is more accurate
than `G^ψ`, provided `(G^ψ_θ)` satisfies the MLRP. (2) `G^2nd` is more accurate than the
truthful-bid (VCG) distributions `G^vcg_θ`, the laws of `b^vcg_θ(v) = v`. -/
theorem proposition_6 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (U : Valuation n) :
    (∀ ψ : Fin n → (Fin n → ℝ) → ℝ, IsStandardAuction ψ →
      ∀ (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ),
        IsSymMonoEqInter E n U (kthPrice n 1) tb₁ β₁ → IsSymMonoEqInter E n U ψ tb β →
        FamilyMLRP E.Θ (bidLaw E β) → MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β)) ∧
    (∀ (tb : TieBreak n) (β : ℝ → ℝ → ℝ), IsSymMonoEqInter E n U (kthPrice n 2) tb β →
      MoreAccurate E.Θ (bidLaw E β) (bidLaw E (fun _ v => v))) := by sorry

end AuctionsExperiments
