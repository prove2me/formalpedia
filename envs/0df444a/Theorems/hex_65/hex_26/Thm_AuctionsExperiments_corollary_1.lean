-- Prove2me | Theorems.hex_65.hex_26.Thm_AuctionsExperiments_corollary_1
-- name    : AuctionsExperiments.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:28.380398+00:00
-- url     : https://prove2.me/theorems/6526d564-d894-51e6-8feb-ab68e3f4d5d1
-- title:
--   Corollary 1 — more accurate bids give a higher value in every monotone decision problem; first-price is best
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$) with a compact state space $\Theta$ and a prior $q_0$ on $\Theta$, let $D$ be any monotone decision problem and let the decision maker observe the $n$ bids, i.i.d. given $\theta$. (1) For any standard auctions $\psi,\psi'$ and symmetric monotone equilibria with (measurable in $\theta$) bid distributions $G^\psi$, $G^{\psi'}$: if $G^\psi$ is more accurate than $G^{\psi'}$ and $(G^{\psi'}_\theta)$ satisfies the MLRP, then $U(D,G^\psi)\ge U(D,G^{\psi'})$. (2) In particular $U(D,G^{1st})\ge U(D,G^{\psi'})$ for every standard auction $\psi'$ and equilibrium whose bid distributions satisfy the MLRP.
--
--   Differences from the source:
--   - encoding: U(D, G) = max over σ : ℝ^n_+ → A → supremum over measurable σ : ℝ^n → ℝ with values in A; reason: attainment is not part of the claim; measurability makes the expectation defined
--   - encoding: expectation over θ ∼ q0 and bids drawn from G_θ → hypotheses that θ ↦ G_θ is measurable (a Markov kernel); reason: the joint law of (θ, bids), hence U, is only defined for a measurable family
--   - reading: u single-peaked in a with maximizer a*(θ) increasing in θ; A finite or a compact interval → MonotoneDP: strictly increasing on A ∩ (−∞, a*(θ)] and strictly decreasing on A ∩ [a*(θ), ∞), a* monotone on Θ; A finite nonempty or [a₀, a₁]; reason: the standard meaning of single-peaked with a unique peak a*(θ) = argmax
--   - encoding: prior q0 ∈ Δ(Θ) → q0 a probability measure on ℝ with q0(Θᶜ) = 0; reason: the same priors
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
--   arXiv:2609.21168v1, Corollary 1, p. 20

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Corollary 1 (arXiv:2609.21168v1, p. 20). `Θ` compact, prior `q0` on `Θ`, `D` a monotone
decision problem, the DM observes the `n` i.i.d. bids. (1) If `G^ψ` is more accurate than `G^ψ'`
and `(G^ψ'_θ)` satisfies the MLRP, then `U(D, G^ψ) ≥ U(D, G^ψ')`. (2) In particular
`U(D, G^1st) ≥ U(D, G^ψ')` for every standard auction `ψ'` whose bids satisfy the MLRP. -/
theorem corollary_1 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (hΘ : IsCompact E.Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 E.Θᶜ = 0)
    (D : MonotoneDP E.Θ) :
    (∀ (ψ ψ' : Fin n → (Fin n → ℝ) → ℝ) (tb tb' : TieBreak n) (β β' : ℝ → ℝ → ℝ),
      IsStandardAuction ψ → IsStandardAuction ψ' →
      IsSymMonoEq E n ψ tb β → IsSymMonoEq E n ψ' tb' β' →
      Measurable (bidLaw E β) → Measurable (bidLaw E β') →
      MoreAccurate E.Θ (bidLaw E β) (bidLaw E β') → FamilyMLRP E.Θ (bidLaw E β') →
      valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤ valueOfInfo D q0 (iidBids n (bidLaw E β))) ∧
    (∀ (ψ' : Fin n → (Fin n → ℝ) → ℝ) (tb₁ tb' : TieBreak n) (β₁ β' : ℝ → ℝ → ℝ),
      IsStandardAuction ψ' →
      IsSymMonoEq E n (kthPrice n 1) tb₁ β₁ → IsSymMonoEq E n ψ' tb' β' →
      Measurable (bidLaw E β₁) → Measurable (bidLaw E β') → FamilyMLRP E.Θ (bidLaw E β') →
      valueOfInfo D q0 (iidBids n (bidLaw E β')) ≤ valueOfInfo D q0 (iidBids n (bidLaw E β₁))) := by sorry

end AuctionsExperiments
