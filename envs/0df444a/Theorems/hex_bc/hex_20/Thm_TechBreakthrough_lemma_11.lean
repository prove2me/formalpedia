-- Prove2me | Theorems.hex_bc.hex_20.Thm_TechBreakthrough_lemma_11
-- name    : TechBreakthrough.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-10-31T02:38:10.891342+00:00
-- url     : https://prove2.me/theorems/bc20b0b1-c1f1-4e83-a628-b70c8c6ddd00
-- title:
--   Lemma 11 — $W=V_b$ (corrected: x_R is assumed to exist)
-- statement:
--   Throughout, $X$ is the diffusion of §4.1 on $\mathcal I=(\alpha,\beta)$, and $R$, $G$, $f$ satisfy the standing assumptions A1–A8 of §4.2 (`Model.Valid`). $x_R$ is a threshold of the stand-alone problem, that is $\{x\in\mathcal I:V_R(x)=R(x)\}=[x_R,\beta)$. $h_1,h_2$ is a pair of positive fundamental solutions of $\mathcal Lu-ru=0$ and $c\in\mathcal I$ is the base point of the scale function. $b$ is a candidate for the free boundary from $\underline m$, and $W=W_b$ is the function of (48)–(54).
--
--   $W=V_b$, where $V_b(x,m)$ is the expected reward (55) of stopping at $\tau_b$, the hitting time of the stopping region. So $W\le V$.
--
--   Differences from the source:
--   - encoding: the diffusion solves (7) in law on the canonical space, with inaccessible (natural) endpoints −∞ ≤ α < β ≤ ∞ → laws P x on C(ℝ≥0, 𝓘); the Brownian motion lives on the canonical space; the Itô integral is the published step-approximation relation; natural means both integrals of Feller's test diverge; α, β are in EReal and limits at the ends are comap filters; reason: σ > 0 recovers the Brownian motion from X, and Feller's classification is what natural means; same instances
--   - reading: G is piecewise C² (undefined in the paper), and A7 holds everywhere G″ is defined → G is C² off a subset of 𝓘 with no accumulation point in 𝓘, with no condition on one-sided limits of G″; A7 at each x where deriv G is differentiable; reason: the weakest natural reading, hence the strongest theorem; every use in the paper goes through the concavity of Ĝ, which survives
--   - correction: A3 guarantees that {x ∈ 𝓘 : V_R(x) = R(x)} = [x_R, β) for some threshold x_R (p.11) → x_R is a hypothesis: x_R ∈ 𝓘 and V_R(x) = R(x) ↔ x_R ≤ x on 𝓘; reason: false as printed: geometric Brownian motion dX = √2 X dW, r = 2, R(x) = −x²/(1 + x⁶), G(x) = √x, f(y) = e^{−y} satisfies A1–A8 with V_R ≡ 0 and {V_R = R} = ∅; such an x_R exists exactly when R > 0 somewhere (lemma_1)
--   - encoding: γ is the constant ratio of (12), for some fixed c ∈ 𝓘 in (13) → γ is that ratio evaluated at c, for an arbitrary c ∈ 𝓘 and an arbitrary fundamental pair; reason: fundamental_solutions shows the ratio does not depend on the point; E itself does not depend on c or on the pair
--   - encoding: b_{m₀} is the maximal solution in J_E⁺ with m_{m₀} = β, for m₀ ∈ (x_R, m_{x_R}) (p.24) → IsCandidate: E(x_R, m₀) > 0, b C¹ on [m₀, β), b(m₀) = x_R, b′ = E(b, ·), and (b(m), m) ∈ J_E with E > 0 for m > m₀; reason: J_E⁺ = E⁻¹((0, ∞)) by the page's own remark (p.24, Lemma 5 (ii)); same functions
--   - encoding: stopping times in T_{X,M} and expectation E_{x,m} under the law of (X, M) → stopping times in T_X under P x, with M = runningMax m a function of the path; reason: p.13: every element of T_{X,M} is P_{x,m}-a.s. in T_X, and M is a function of X and m; same values
--   - encoding: the Stieltjes integral ∫_0^τ … dM_t → the integral over (0, τ], or (0, ∞) when τ = ∞, against the Stieltjes measure of t ↦ M_{t∨0}; reason: M is continuous and nondecreasing, so the measure has no atoms; same value
-- source:
--   Décamps, Gensbittel & Mariotti, Investment Timing and Technological Breakthroughs, arXiv:2106.05112v1, Lemma 11, p.34; (55), p.27

import Definitions.hex_84.hex_95.Def_TechBreakthrough_Model_Valid
import Definitions.hex_48.hex_08.Def_TechBreakthrough_Model_stopRegion
import Definitions.hex_9f.hex_3d.Def_TechBreakthrough_Model_Wb
import Definitions.hex_cf.hex_c7.Def_TechBreakthrough_Model_tauB

open MeasureTheory Filter
open scoped NNReal Topology

namespace TechBreakthrough

/-- Lemma 11, arXiv:2106.05112v1, p.34: `W = V_b`, where `V_b` is the value (55), p.27, of stopping at
`τ_b`, and `W = W_b` for a candidate `b`. -/
theorem lemma_11 (M : Model) (hM : M.Valid) {c : ℝ} (hc : c ∈ M.I) {h₁ h₂ : ℝ → ℝ}
    (hh : M.IsFundamentalPair h₁ h₂) {xR : ℝ} (hxR : M.IsThreshold xR)
    {mLow : ℝ} {b : ℝ → ℝ} (hb : M.IsCandidate c h₁ h₂ xR mLow b) :
    ∀ z ∈ M.domain,
      M.Wb c h₁ h₂ xR mLow b z.1 z.2 = ∫ ω, M.payoff z.2 (M.tauB xR mLow b z.2) ω ∂M.P z.1 := by sorry

end TechBreakthrough
