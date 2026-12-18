-- Prove2me | Theorems.hex_8a.hex_dc.Thm_AuctionsExperiments_proposition_C_1
-- name    : AuctionsExperiments.proposition_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:18.072624+00:00
-- url     : https://prove2.me/theorems/8adc9c1d-5303-5f2d-a84c-8f7e0fa2d73d
-- title:
--   Proposition C.1 — with an entry fee, first-price is most accurate among auctions with MLRP bids
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$) with an entry fee $p\ge0$, $p<\overline v_\theta$ for every $\theta$: for every standard auction $\psi$ and all symmetric monotone cutoff equilibria of the first-price auction and of $\psi$ with entry fee $p$, $G^{1st,p}$ is more accurate than $G^{\psi,p}$ provided $(G^{\psi,p}_\theta)$ satisfies the MLRP; bids of nonparticipants are recorded as $0$.
--
--   Differences from the source:
--   - reading: cutoff c_θ < v̄_θ “uniquely determined by c_θ F_θ(c_θ)^{n−1} = p” → the cutoff is the lowest participating type, required to exist (∃ c < v̄_θ); the equation is not imposed; reason: the equation is a consequence of equilibrium and is not uniquely solvable when p = 0 < v̲_θ
--   - encoding: entry decision and bid chosen simultaneously → an action is a real number; negative = stay out, x ≥ 0 = participate and bid x; best responses among all actions; reason: the same strategy space
--   - encoding: “for any p” (with p < v̄_θ for each θ, p. 5) → 0 ≤ p and p < v̄_θ for all θ ∈ Θ; reason: the standing assumption of Online Appendix C
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
-- source:
--   arXiv:2609.21168v1, Online Appendix, Proposition C.1, p. 5 (PDF 50)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_62.hex_f0.Def_AuctionsExperiments_EntryFee

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition C.1 (arXiv:2609.21168v1, Online Appendix p. 5 = PDF 50). For any entry fee
`p ≥ 0` with `p < v_high θ` for every state, any standard auction `ψ` and any symmetric monotone
cutoff equilibria of the first-price auction and of `ψ` with entry fee `p`, `G^{1st,p}` is more
accurate than `G^{ψ,p}`, provided `(G^{ψ,p}_θ)` satisfies the MLRP. -/
theorem proposition_C_1 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp : ∀ θ ∈ E.Θ, p < E.vhi θ) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsEntryEq E n (kthPrice n 1) tb₁ p β₁) (h : IsEntryEq E n ψ tb p β)
    (hG : FamilyMLRP E.Θ (entryBidLaw E β)) :
    MoreAccurate E.Θ (entryBidLaw E β₁) (entryBidLaw E β) := by sorry

end AuctionsExperiments
