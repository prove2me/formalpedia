-- Prove2me | Theorems.hex_cf.hex_07.Thm_WSSRobust_proposition_39
-- name    : WSSRobust.proposition_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:14.395215+00:00
-- url     : https://prove2.me/theorems/cf07d7c2-f540-5604-abd6-707a42c3ef2b
-- title:
--   Proposition 39 (global budget: tight $\Theta(\theta)$ floor, and growing error for $\theta=n\varepsilon$) (corrected: the upper bound of eq. (45) carries $+\eta(n,d)$)
-- statement:
--   Let $\rho$ be mixed ($p_1<1$, $p=\operatorname{spec}\rho$), $(v_k)$ an orthonormal eigenbasis along $p$, and $\tau$ as in eq. (44). For $\theta\in(0,\tfrac12)$ and $n\ge1$, write $G_\theta=\{\omega:T(\omega,\rho^{\otimes n})\le\theta\}$.
--
--   (i) Every $\omega\in G_\theta$ has $\mathbb E^\omega_{\rm meas}[\tfrac12\|\hat p-p\|_1]\le\theta+\eta(n,d)$.
--
--   (ii) The state $\omega=(1-\theta)\rho^{\otimes n}+\theta\tau$ lies in $G_\theta\cap M_0$, and the error of weak Schur sampling on it is at least $\theta(1-p_1)$.
--
--   (iii) Consider the targets $\rho$ and $|v_1\rangle\langle v_1|$, each with adversarial inputs from its own class $G_\theta$. For every measurement and estimator, the larger of the two worst-case expected errors is at least $\theta(1-p_1)$.
--
--   Eq. (45): for every $\varepsilon>0$ and $n\ge1$, $(1-p_1)\min(n\varepsilon,\tfrac12)\le\sup_{\omega\in G_{n\varepsilon}}\mathbb E^\omega_{\rm meas}[\tfrac12\|\hat p-p\|_1]\le\min(n\varepsilon,1)+\eta(n,d)$. Some $\omega\in G_{n\varepsilon}$ attains the lower value, and every $\omega\in G_{n\varepsilon}$ obeys the upper bound. Here $G_{n\varepsilon}$ uses the same formula for $n\varepsilon\ge\tfrac12$.
--
--   Differences from the source:
--   - correction: eq. (45): sup_{ω∈G_{nε}} E^ω[½‖p̂ − p‖₁] ≍ min(nε, 1) (up to ρ-dependent constants) → (1 − p_1)·min(nε, ½) ≤ sup ≤ min(nε, 1) + η(n, d) for every ε > 0 and n ≥ 1; reason: the printed upper direction is false: at n = 1 weak Schur sampling always outputs λ = (1), so already the admissible input ρ has error 1 − p_1 > 0 while min(ε, 1) → 0 as ε → 0 (DISPROOF.md); the repair adds the noiseless term η(n, d), which is what the proof's (i) with θ = min(nε, 1) gives; the lower direction is the proof's (ii)/(iii) with θ = nε and monotonicity of G_θ, and (1 − p_1)·min(nε, ½) ≥ ½(1 − p_1)·min(nε, 1)
--   - generalization: G_θ only for θ ∈ [0, ½) (Definition 36) → G_θ by the same formula for every real θ, used at θ = nε ≥ ½ in (45); reason: needed to state (45) at all n; for θ < ½ it is the source's class
--   - encoding: sup over ω ∈ G_θ of E^ω_meas[...] ≤ b and ≥ a → every ω ∈ G_θ has value ≤ b, and some ω ∈ G_θ has value ≥ a; reason: a supremum is ≤ b iff every member is, and ≥ a when some member is (the converse uses attainment, which the explicit witness provides); same instances
--   - encoding: indices k ∈ [d], rows 1..d, p_1, p_d → Fin d (0-based): Lean index k is the paper's k+1, index 0 is p_1; reason: relabeling
--   - encoding: every measurement on n copies and every estimator → every Protocol: an OperatorPOVM on a measurable outcome space in Type and a measurable estimator into ℝ^d; expectations as [0,∞]-valued lower integrals; reason: no finiteness of the outcome space is assumed; lower integrals need no integrability hypothesis and agree with the paper's expectations
--   - encoding: d implicit (mixed ρ forces d ≥ 2) → [NeZero d] instance; reason: only makes the index 0 available
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 39, p. 18

import Mathlib
import Definitions.hex_85.hex_21.Def_WSSRobust_Estimation

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

/-- Proposition 39 (Global budget: tight Θ(θ) floor, and growing error for θ = nε),
arXiv:2610.03582v3, pp. 18–19, eq. (45). Let `ρ` be mixed (`p_1 < 1`, `p = spec ρ`), `(v_k)` an
orthonormal eigenbasis along `p`, and `τ` as in eq. (44). For every `θ ∈ (0, ½)` and `n ≥ 1`,
over the class `G_θ = {ω : T(ω, ρ^{⊗n}) ≤ θ}`:
(i) every `ω ∈ G_θ` has `E^ω_meas[½‖p̂ − p‖₁] ≤ θ + η(n, d)`;
(ii) `ω = (1 − θ) ρ^{⊗n} + θ τ` lies in `G_θ ∩ M_0`, and the error of weak Schur sampling on it
is at least `θ(1 − p_1)`;
(iii) for every measurement and estimator, the larger of the worst-case expected errors for the
targets `ρ` and `|v_1⟩⟨v_1|`, each against its own class `G_θ`, is at least `θ(1 − p_1)`.
Eq. (45), as two-sided bounds: for every `ε > 0` and `n ≥ 1`,
`(1 − p_1) min(nε, ½) ≤ sup_{ω ∈ G_{nε}} E^ω_meas[½‖p̂ − p‖₁] ≤ min(nε, 1) + η(n, d)`. -/
theorem proposition_39 {d : ℕ} [NeZero d] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) (hmixed : spec ρ 0 < 1) (v : Fin d → EuclideanSpace ℂ (Fin d))
    (hv : IsSortedEigenbasis ρ v) :
    (∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ n : ℕ, 1 ≤ n →
      (∀ ω ∈ globalClass n ρ θ, expMeas ω (loss (spec ρ)) ≤ θ + eta n d) ∧
      (∀ ω : Op d n,
        ω = ((1 - θ : ℝ) : ℂ) • piKron n ρ + (θ : ℂ) • eigenMixture n (spec ρ) v →
        ω ∈ globalClass n ρ θ ∧ ω ∈ marginalClass n ρ 0 ∧
          θ * (1 - spec ρ 0) ≤ expMeas ω (loss (spec ρ))) ∧
      (∀ P : Protocol d n,
        ENNReal.ofReal (θ * (1 - spec ρ 0)) ≤
          max (worstRisk P ρ (globalClass n ρ θ))
            (worstRisk P (pureDensity (v 0)) (globalClass n (pureDensity (v 0)) θ)))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
      (∃ ω ∈ globalClass n ρ (n * ε),
        (1 - spec ρ 0) * min (n * ε) (1 / 2) ≤ expMeas ω (loss (spec ρ))) ∧
      (∀ ω ∈ globalClass n ρ (n * ε),
        expMeas ω (loss (spec ρ)) ≤ min (n * ε) 1 + eta n d)) := by sorry

end WSSRobust
