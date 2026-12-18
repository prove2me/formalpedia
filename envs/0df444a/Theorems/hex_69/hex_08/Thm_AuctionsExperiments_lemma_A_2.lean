-- Prove2me | Theorems.hex_69.hex_08.Thm_AuctionsExperiments_lemma_A_2
-- name    : AuctionsExperiments.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:31.149743+00:00
-- url     : https://prove2.me/theorems/6908c549-c8dd-5e09-aeac-5ad3b49e42be
-- title:
--   Lemma A.2 — Lemma 1 under imperfect state observation (with affiliation and continuity)
-- statement:
--   In the setting of Section 5.2, consider two standard auctions with symmetric monotone equilibria $(b_\xi)$, $(\hat b_\xi)$ (jointly measurable in $(\xi,v)$) and bid distributions $G$, $\hat G$. Suppose 1. $b_\xi(\hat b_\xi^{-1}(b))$ is increasing in $\xi$ for every bid $b\in\mathbb R_+$; 2. $(\theta,\xi,b_\xi(v))$ is affiliated; 3. every $G_\theta$ is continuous. Then $G$ is more accurate than $\hat G$.
--
--   Differences from the source:
--   - reading: the joint distribution of (θ, ξ, v_1, …, v_n) admits a density; conditional on ξ the v_i are i.i.d. with density f_ξ → ImperfectObs: a Lebesgue density p(θ, ξ, v), with ∫ p dθ = g(ξ) ∏ f_ξ(v_i) for every (ξ, v); reason: a density version with the conditional-i.i.d. factorization everywhere exists whenever it holds almost everywhere
--   - encoding: states θ ∈ Θ and conditional laws given θ → S.Θ = states with 0 < marginal density < ∞; G_θ = conditional law of bidder 1’s bid computed from p; reason: conditional laws are only defined there
--   - encoding: bidding functions b_ξ(v_i) → hypotheses that (ξ, v) ↦ b_ξ(v) is jointly measurable; reason: the bid distributions G_θ and the joint law of bids are only defined for a measurable selection
--   - reading: “affiliated” (Milgrom–Weber) → Affiliated: an MTP₂ density with respect to a product of σ-finite measures on the coordinates; reason: bids need not have Lebesgue densities; with Lebesgue reference measures this is Milgrom–Weber affiliation
--   - encoding: b_θ(v̄_θ) := lim_{v→v̄_θ} b_θ(v) (footnote 7) → extBid in EReal: β θ v for v < v̄_θ, sup_{I_θ} β θ (possibly +∞) at v̄_θ; reason: the limit of an increasing function is its supremum, which may be +∞
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
-- source:
--   arXiv:2609.21168v1, Lemma A.2, p. 37

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation
import Definitions.hex_81.hex_88.Def_AuctionsExperiments_ImperfectObs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Lemma A.2 (arXiv:2609.21168v1, p. 37). In the setting of Section 5.2, consider two standard
auctions with symmetric monotone equilibria `(b_ξ)`, `(b̂_ξ)` (jointly measurable in `(ξ, v)`) and
bid distributions `G`, `Ĝ`. Suppose 1. `b_ξ(b̂_ξ⁻¹(b))` is increasing in `ξ` for all bids `b`;
2. `(θ, ξ, b_ξ(v))` is affiliated; 3. every `G_θ` is continuous. Then `G` is more accurate than
`Ĝ`. -/
theorem lemma_A_2 (n : ℕ) [NeZero n] (hn : 2 ≤ n) (S : ImperfectObs n)
    (ψ ψ' : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ) (hψ' : IsStandardAuction ψ')
    (tb tb' : TieBreak n) (β β' : ℝ → ℝ → ℝ) (h : S.IsEq ψ tb β) (h' : S.IsEq ψ' tb' β')
    (hmeas : Measurable (fun z : ℝ × ℝ => β z.1 z.2))
    (hmeas' : Measurable (fun z : ℝ × ℝ => β' z.1 z.2))
    (h1 : ∀ x : ℝ, 0 ≤ x →
      MonotoneOn (fun ξ => extBid S.sig β ξ (leftInv S.sig β' ξ x)) S.sig.Θ)
    (h2 : Affiliated (S.jointOneBid β))
    (h3 : ∀ θ ∈ S.Θ, Continuous (fun x => cdfOf (S.bidLaw β θ) x)) :
    MoreAccurate S.Θ (S.bidLaw β) (S.bidLaw β') := by sorry

end AuctionsExperiments
