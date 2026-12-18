-- Prove2me | Theorems.hex_cc.hex_41.Thm_AuctionsExperiments_corollary_2
-- name    : AuctionsExperiments.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:21.777593+00:00
-- url     : https://prove2.me/theorems/cc412c6a-0a7c-5d21-a359-c3a01b54db3c
-- title:
--   Corollary 2 — first-price bids can be almost fully informative while second-price bids are almost uninformative
-- statement:
--   Let $\Theta=A=[a,b]$ with $a<b$, let the prior have a continuous, strictly positive density $q$ on $\Theta$, and let the loss $\ell:\mathbb R_+\to\mathbb R_+$ be strictly increasing and continuous with $\ell(0)=0$. Fix $n,m\ge2$. (1) For every $\varepsilon>0$ there are value distributions $(F_\theta)_{\theta\in\Theta}$ satisfying all assumptions of Section 2 (jointly measurable in $(\theta,v)$) under which the $m$-bidder first-price auction and the $n$-bidder second-price auction have symmetric monotone equilibria, and every such equilibrium satisfies $L(G^{1st}_m)\le\varepsilon$ and $L(G^{2nd}_n)\ge L_\emptyset-\varepsilon$. (2) Thus $\sup_{(F_\theta)}L(G^{2nd}_n)/L(G^{1st}_m)=\infty$: for every $M$ there are such $(F_\theta)$ with $L(G^{1st}_m)>0$ and $M\cdot L(G^{1st}_m)\le L(G^{2nd}_n)$.
--
--   Differences from the source:
--   - encoding: L(G) = min over σ : ℝ^n_+ → Θ, L_∅ = min over θ̂ ∈ Θ; L(G2nd) ≥ L∅ − ε → infima over measurable σ : ℝ^n → Θ and over θ̂ ∈ Θ of ℝ≥0∞ lintegrals; L∅ ≤ L(G2nd) + ε; reason: attainment is not part of the claim; losses are nonnegative
--   - encoding: sup_{(F_θ)} L(G^2nd_n)/L(G^1st_m) = ∞ → for every M there are (F_θ) with 0 < L(G^1st_m) and M·L(G^1st_m) ≤ L(G^2nd_n); reason: avoids x/0 in ℝ≥0∞; L > 0 is asserted on p. 21
--   - reading: value distributions (F_θ) with L(G^1st_m) … (the equilibria are presupposed) → the constructed (F_θ) is jointly measurable in (θ, v) and both auctions have symmetric monotone equilibria for every tie-breaking rule; the loss bounds hold for every such equilibrium; reason: L(G) needs a measurable family and the equilibria; both are known for the first- and second-price auctions (p. 13)
--   - encoding: loss ℓ : ℝ_+ → ℝ_+ strictly increasing, continuous, ℓ(0) = 0; prior with continuous positive density → l : ℝ → ℝ with l 0 = 0, strictly increasing and continuous on [0, ∞); prior priorOfDensity [a, b] q with ∫ q = 1; reason: only values on ℝ_+ are used
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: compact interval Θ = A (Section 4.1) → Θ = [a, b] with a < b; reason: a degenerate interval makes every loss 0, so the ratio clause (and L > 0, asserted on p. 21) presupposes a nondegenerate interval
-- source:
--   arXiv:2609.21168v1, Corollary 2, p. 22

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Corollary 2 (arXiv:2609.21168v1, p. 22). Let `Θ = A = [a, b]` (`a < b`), let the prior have a
continuous, strictly positive density `q` on `Θ`, and let the loss `ℓ : ℝ_+ → ℝ_+` be strictly
increasing and continuous with `ℓ(0) = 0`. Fix `n, m ≥ 2`.
(1) For every `ε > 0` there are value distributions `(F_θ)_{θ ∈ Θ}` satisfying all assumptions of
Section 2 (and jointly measurable in `(θ, v)`) under which the `m`-bidder first-price and the
`n`-bidder second-price auctions have symmetric monotone equilibria, and every such equilibrium
satisfies `L(G^1st_m) ≤ ε` and `L(G^2nd_n) ≥ L_∅ − ε`.
(2) `sup_{(F_θ)} L(G^2nd_n) / L(G^1st_m) = ∞`: for every `M` there are such `(F_θ)` with
`0 < L(G^1st_m)` and `M · L(G^1st_m) ≤ L(G^2nd_n)`. -/
theorem corollary_2 (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq_cont : ContinuousOn q (Icc a b))
    (hq_pos : ∀ θ ∈ Icc a b, 0 < q θ)
    (hq_total : ∫⁻ θ in Icc a b, ENNReal.ofReal (q θ) = 1)
    (l : ℝ → ℝ) (hl0 : l 0 = 0) (hl_mono : StrictMonoOn l (Ici 0))
    (hl_cont : ContinuousOn l (Ici 0)) (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (∀ ε : ℝ, 0 < ε → ∃ E : ValueFamily, E.Θ = Icc a b ∧ E.MLRP ∧
      Measurable (fun z : ℝ × ℝ => E.f z.1 z.2) ∧
      (∀ tb : TieBreak m, ∃ β : ℝ → ℝ → ℝ, IsSymMonoEq E m (kthPrice m 1) tb β) ∧
      (∀ tb : TieBreak n, ∃ β : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n 2) tb β) ∧
      (∀ (tb : TieBreak m) (β : ℝ → ℝ → ℝ), IsSymMonoEq E m (kthPrice m 1) tb β →
        predLoss (n := m) (Icc a b) l (priorOfDensity (Icc a b) q) (bidLaw E β) ≤
          ENNReal.ofReal ε) ∧
      (∀ (tb : TieBreak n) (β : ℝ → ℝ → ℝ), IsSymMonoEq E n (kthPrice n 2) tb β →
        noInfoLoss (Icc a b) l (priorOfDensity (Icc a b) q) ≤
          predLoss (n := n) (Icc a b) l (priorOfDensity (Icc a b) q) (bidLaw E β) +
            ENNReal.ofReal ε)) ∧
    (∀ M : ℝ, ∃ E : ValueFamily, E.Θ = Icc a b ∧ E.MLRP ∧
      Measurable (fun z : ℝ × ℝ => E.f z.1 z.2) ∧
      (∀ tb : TieBreak m, ∃ β : ℝ → ℝ → ℝ, IsSymMonoEq E m (kthPrice m 1) tb β) ∧
      (∀ tb : TieBreak n, ∃ β : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n 2) tb β) ∧
      ∀ (tb₁ : TieBreak m) (β₁ : ℝ → ℝ → ℝ) (tb₂ : TieBreak n) (β₂ : ℝ → ℝ → ℝ),
        IsSymMonoEq E m (kthPrice m 1) tb₁ β₁ → IsSymMonoEq E n (kthPrice n 2) tb₂ β₂ →
        0 < predLoss (n := m) (Icc a b) l (priorOfDensity (Icc a b) q) (bidLaw E β₁) ∧
        ENNReal.ofReal M * predLoss (n := m) (Icc a b) l (priorOfDensity (Icc a b) q) (bidLaw E β₁)
          ≤ predLoss (n := n) (Icc a b) l (priorOfDensity (Icc a b) q) (bidLaw E β₂)) := by sorry

end AuctionsExperiments
