-- Prove2me | Theorems.hex_50.hex_b5.Thm_AuctionsExperiments_proposition_1
-- name    : AuctionsExperiments.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:12.532957+00:00
-- url     : https://prove2.me/theorems/50b5bb40-792f-5123-9d06-366347c463b2
-- title:
--   Proposition 1 — G^1st ≻ G^2nd ≻ G^3rd and G^1st ≻ G^all
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$), for all symmetric monotone equilibria of the auctions involved: (1) $G^{1st}$ is more accurate than $G^{2nd}$, and, when $n\ge3$, $G^{2nd}$ is more accurate than $G^{3rd}$ for every symmetric monotone equilibrium of the third-price auction (if one exists); (2) $G^{1st}$ is more accurate than $G^{all}$. No MLRP of the dominated bid distributions is assumed.
--
--   Differences from the source:
--   - reading: “G^3rd … the unique symmetric monotone equilibrium of the third-price auction whenever it exists” → for n ≥ 3, every symmetric monotone equilibrium of the third-price auction (vacuous if none exists); reason: the third-price auction needs n ≥ 3; existence is a hypothesis of the clause
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Proposition 1, p. 13

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 1 (arXiv:2609.21168v1, p. 13). For all symmetric monotone equilibria of the
auctions involved (under any tie-breaking rules): 1. `G^1st` is more accurate than `G^2nd`, which
in turn is more accurate than `G^3rd` (when `n ≥ 3` and the third-price auction has an
equilibrium); 2. `G^1st` is more accurate than `G^all`. No MLRP of the dominated bids is assumed. -/
theorem proposition_1 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) :
    (∀ (tb₁ tb₂ : TieBreak n) (β₁ β₂ : ℝ → ℝ → ℝ),
      IsSymMonoEq E n (kthPrice n 1) tb₁ β₁ → IsSymMonoEq E n (kthPrice n 2) tb₂ β₂ →
      MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β₂)) ∧
    (3 ≤ n → ∀ (tb₂ tb₃ : TieBreak n) (β₂ β₃ : ℝ → ℝ → ℝ),
      IsSymMonoEq E n (kthPrice n 2) tb₂ β₂ → IsSymMonoEq E n (kthPrice n 3) tb₃ β₃ →
      MoreAccurate E.Θ (bidLaw E β₂) (bidLaw E β₃)) ∧
    (∀ (tb₁ tba : TieBreak n) (β₁ βa : ℝ → ℝ → ℝ),
      IsSymMonoEq E n (kthPrice n 1) tb₁ β₁ → IsSymMonoEq E n (allPay n) tba βa →
      MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E βa)) := by sorry

end AuctionsExperiments
