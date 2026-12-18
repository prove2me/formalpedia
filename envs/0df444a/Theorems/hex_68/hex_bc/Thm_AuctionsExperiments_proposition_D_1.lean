-- Prove2me | Theorems.hex_68.hex_bc.Thm_AuctionsExperiments_proposition_D_1
-- name    : AuctionsExperiments.proposition_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:53.840479+00:00
-- url     : https://prove2.me/theorems/68bcf7ed-0ff1-5cc6-be7b-7c9433d70fd3
-- title:
--   Proposition D.1 — under equilibrium uniqueness, G^ψ more accurate than G^1st implies the converse
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$), suppose the standard auction $\psi$ admits a unique symmetric monotone equilibrium (for the tie-breaking rule used), with bid distributions $G^\psi$. If $G^\psi$ is more accurate than $G^{1st}$ (for any first-price equilibrium), then $G^{1st}$ is more accurate than $G^\psi$. No MLRP of $G^\psi$ is assumed.
--
--   Differences from the source:
--   - encoding: “ψ admits a unique symmetric monotone equilibrium” → an equilibrium β exists and every equilibrium agrees with β on every I_θ (same tie-breaking rule); reason: bidding functions are only defined on I_θ
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Online Appendix, Proposition D.1, p. 7 (PDF 52)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition D.1 (arXiv:2609.21168v1, Online Appendix p. 7 = PDF 52). Suppose the standard
auction `ψ` admits a unique symmetric monotone equilibrium `β` (for the tie-breaking rule `tb`),
with bid distributions `G^ψ`. If `G^ψ` is more accurate than `G^1st`, then `G^1st` is more
accurate than `G^ψ` (no MLRP of `G^ψ` assumed). -/
theorem proposition_D_1 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ) (tb : TieBreak n)
    (β : ℝ → ℝ → ℝ) (hβ : IsSymMonoEq E n ψ tb β)
    (huniq : ∀ β' : ℝ → ℝ → ℝ, IsSymMonoEq E n ψ tb β' → ∀ θ ∈ E.Θ, EqOn (β' θ) (β θ) (E.I θ))
    (tb₁ : TieBreak n) (β₁ : ℝ → ℝ → ℝ) (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁)
    (hacc : MoreAccurate E.Θ (bidLaw E β) (bidLaw E β₁)) :
    MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β) := by sorry

end AuctionsExperiments
