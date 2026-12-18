-- Prove2me | Theorems.hex_6d.hex_cd.Thm_AuctionsExperiments_corollary_B_1
-- name    : AuctionsExperiments.corollary_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:45.170734+00:00
-- url     : https://prove2.me/theorems/6dcd4666-b367-56c7-9989-537eceed871a
-- title:
--   Corollary B.1 — i.i.d. types: accuracy plus MLRP orders the value of any fixed set of bid order statistics
-- statement:
--   In an i.i.d. type setting (types i.i.d. $F_\theta$ given $\theta$, with the assumptions of Section 2; compact $\Theta$ and prior $q_0$ on $\Theta$), let $(b_\theta)$, $(\hat b_\theta)$ be the bidding functions of two auction formats (continuous, strictly increasing, nonnegative on $I_\theta$) with bid distributions $G$, $\hat G$ measurable in $\theta$. If $G$ is more accurate than $\hat G$ and $\hat G$ satisfies the MLRP, then for any $K\subseteq\{1,\dots,n\}$, $U(D,H)\ge U(D,\hat H)$ for every monotone decision problem $D$, where $H_\theta$ ($\hat H_\theta$) is the law of the order statistics $(b_{(k)})_{k\in K}$ of $n$ i.i.d. bids from $G_\theta$ ($\hat G_\theta$).
--
--   Differences from the source:
--   - generalization: two auction formats ψ, ψ̂ in an i.i.d. type setting (Section 2, Section 5.1 or the multi-unit setting), i.e. their equilibrium bids → any two families of bidding functions continuous, strictly increasing and nonnegative on I_θ, applied to i.i.d. F_θ types; reason: in each of the three settings the bids are b_θ(v_i) with such b_θ; the proof uses only this
--   - encoding: expectation over θ ∼ q0 and bids drawn from G_θ → hypotheses that θ ↦ G_θ is measurable (a Markov kernel); reason: the joint law of (θ, bids), hence U, is only defined for a measurable family
--   - encoding: U(D, G) = max over σ : ℝ^n_+ → A → supremum over measurable σ : ℝ^n → ℝ with values in A; reason: attainment is not part of the claim; measurability makes the expectation defined
--   - reading: u single-peaked in a with maximizer a*(θ) increasing in θ; A finite or a compact interval → MonotoneDP: strictly increasing on A ∩ (−∞, a*(θ)] and strictly decreasing on A ∩ [a*(θ), ∞), a* monotone on Θ; A finite nonempty or [a₀, a₁]; reason: the standard meaning of single-peaked with a unique peak a*(θ) = argmax
--   - encoding: K ⊆ {1, …, n} → K : Finset (Fin n), ranks from 0; reason: indexing convention
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Online Appendix, Corollary B.1, p. 2 (PDF 47)

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Corollary B.1 (arXiv:2609.21168v1, Online Appendix p. 2 = PDF 47). In an i.i.d. type setting
(types i.i.d. `F_θ` given `θ`; bids `b_θ(v_i)`, `b̂_θ(v_i)` under two auction formats, with
continuous, strictly increasing, nonnegative bidding functions), if `G` is more accurate than `Ĝ`
and `Ĝ` satisfies the MLRP, then for any set `K` of ranks, observing the bid order statistics
`(b_(k))_{k ∈ K}` gives `U(D, H) ≥ U(D, Ĥ)` for every monotone decision problem `D`
(`Θ` compact, prior `q0` on `Θ`). -/
theorem corollary_B_1 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) (hΘ : IsCompact E.Θ)
    (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 E.Θᶜ = 0) (b b' : ℝ → ℝ → ℝ)
    (hb : ∀ θ ∈ E.Θ, ContinuousOn (b θ) (E.I θ) ∧ StrictMonoOn (b θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b θ v)
    (hb' : ∀ θ ∈ E.Θ, ContinuousOn (b' θ) (E.I θ) ∧ StrictMonoOn (b' θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b' θ v)
    (hmeas : Measurable (bidLaw E b)) (hmeas' : Measurable (bidLaw E b'))
    (hacc : MoreAccurate E.Θ (bidLaw E b) (bidLaw E b')) (hG : FamilyMLRP E.Θ (bidLaw E b'))
    (K : Finset (Fin n)) (D : MonotoneDP E.Θ) :
    valueOfInfo D q0 (orderStatLaw n K (iidBids n (bidLaw E b'))) ≤
      valueOfInfo D q0 (orderStatLaw n K (iidBids n (bidLaw E b))) := by sorry

end AuctionsExperiments
