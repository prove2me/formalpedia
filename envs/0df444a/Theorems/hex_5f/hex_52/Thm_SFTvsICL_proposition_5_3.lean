-- Prove2me | Theorems.hex_5f.hex_52.Thm_SFTvsICL_proposition_5_3
-- name    : SFTvsICL.proposition_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:27.83149+00:00
-- url     : https://prove2.me/theorems/5f520ced-d57f-55ce-bf47-f0cd80a05982
-- title:
--   Proposition 5.3 — a Stackelberg equilibrium with finite price and profit exists (corrected: h continuous)
-- statement:
--   Suppose $h$ satisfies the regularity conditions and is continuous, and $\alpha=1$. Take a compact feasible type space with distribution $T$ and rates $0<R_{\rm ICL}<R_{\rm SFT}$, and assume
--   $$\sup_{t\in\mathcal T}\ ((d-r)\tau+r\zeta)^2(d-r)^{-1}\tilde\sigma^{-2}+\bar\sigma^2r(\pi\zeta-\bar\sigma^2)\pi^{-2}\tilde\sigma^{-2}<\infty$$
--   (so $d>r$ on $\mathcal T$). Then a Stackelberg equilibrium $(p^*,\pi^*,R^*)$ of Definition 5.1 exists, with $p^*<\infty$ and $I(p^*)=(p^*-1)R^*<\infty$.
--
--   Differences from the source:
--   - correction: Proposition 5.3 under the regularity conditions of h → h is moreover continuous; reason: the proof takes the follower equilibrium from Theorem 4.1 (p. 68), whose existence needs continuity of h (see Theorem 4.1). With a jump in h, follower equilibria fail on a price interval (the jump construction of Theorem 4.1, moved in p). The leader's problem may then have no maximizer: when the profit is decreasing on the right of the gap, its supremum is approached at the open end of the gap. Excluded case: discontinuous h
--   - encoding: sup_{t∈T}[((d − r)τ + rζ)²(d − r)⁻¹σ̃⁻² + σ̄²r(πζ − σ̄²)π⁻²σ̃⁻²] < ∞ → d > r for every t ∈ T, and the family is bounded above (BddAbove of its image); reason: the supremum is finite iff every term is finite (d ≠ r) and the family is bounded above
--   - encoding: 'with p* < ∞ and I(p*) < ∞' → p* and R* are real numbers (IsStackelbergEq); reason: finiteness is automatic for real values
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
--   - encoding: type space T compact with Borel σ-algebra and distribution T (p. 8) → a compact set S of feasible types and a probability measure T on ℝ⁷ (Borel) with T(Sᶜ) = 0 (IsTypeSpace); reason: the same type distributions; S carries T
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition 5.3, p. 26

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Proposition 5.3** (arXiv:2607.14371v1, p. 26), with continuity of `h` added. If `h` satisfies
the regularity conditions and is continuous, `α = 1`, and
`sup_{t ∈ T} [((d − r)τ + rζ)²(d − r)⁻¹σ̃⁻² + σ̄²r(πζ − σ̄²)π⁻²σ̃⁻²] < ∞` (every term finite, i.e.
`d > r` on `T`, and the family bounded above), then a Stackelberg equilibrium `(p*, π*, R*)`
(Definition 5.1) exists; `p* < ∞` and `I(p*) = (p* − 1)R* < ∞` hold as `p*, R*` are real. -/
theorem proposition_5_3 (S : Set UserType) (T : Measure UserType) (hS : IsTypeSpace S T)
    (RI RS : ℝ) (hRI : 0 < RI) (hRS : RI < RS) (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h)
    (hcont : Continuous h) (hdr : ∀ t ∈ S, t.r < t.d)
    (hsup : BddAbove ((fun t : UserType =>
      ((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 / ((t.d - t.r) * t.sigt ^ 2) +
        t.sigbar ^ 2 * t.r * (t.piv * t.zeta - t.sigbar ^ 2) / (t.piv ^ 2 * t.sigt ^ 2)) '' S)) :
    ∃ (pstar : ℝ) (π : Kernel UserType Action) (R : ℝ≥0),
      IsStackelbergEq (fun p => game41 1 T RI RS p h Set.univ) pstar π R := by sorry

end SFTvsICL
