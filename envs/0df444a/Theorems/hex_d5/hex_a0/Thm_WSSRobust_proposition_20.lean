-- Prove2me | Theorems.hex_d5.hex_a0.Thm_WSSRobust_proposition_20
-- name    : WSSRobust.proposition_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:39.450637+00:00
-- url     : https://prove2.me/theorems/d5a0ec2e-ee79-5d55-a4b3-2c7bbda8b889
-- title:
--   Proposition 20 (optimality of both terms): $\varepsilon-\eta\le\sup\le\varepsilon+\eta$, floor $\varepsilon/2$, $\max\{\varepsilon/2,\eta^\star\}$ (corrected: (ii)–(iv) need $d\ge2$)
-- statement:
--   Let $\rho$ be a state on $\mathbb C^d$ with $p=\operatorname{spec}\rho$, and let $\varepsilon\ge0$.
--
--   (i) Let $\sigma$ be a state with $T(\sigma,\rho)\le\varepsilon$, and $n\ge1$. Then $\sigma^{\otimes n}=E(\rho^{\otimes n})$ for some $E\in\mathcal C^\otimes_\varepsilon$, and $\mathbb E^{\sigma^{\otimes n}}_{\rm meas}[\tfrac12\|\hat p-p\|_1]\ge\tfrac12\|\operatorname{spec}\sigma-p\|_1-\eta(n,d)$ (eq. (29)).
--
--   (ii) Suppose $\rho$ has full rank, $d\ge2$ and $\varepsilon\le p_d$. Let $v_1,\dots,v_d$ be an orthonormal eigenbasis of $\rho$ with $\rho v_k=p_kv_k$. Then $\sigma=\rho+\varepsilon(|v_1\rangle\langle v_1|-|v_d\rangle\langle v_d|)$ is a state with $T(\sigma,\rho)=\varepsilon$ and $\tfrac12\|\operatorname{spec}\sigma-p\|_1=\varepsilon$. For every $n\ge1$, $\varepsilon-\eta(n,d)\le\sup_{E\in\mathcal C^\otimes_\varepsilon}\mathbb E^{E(\rho^{\otimes n})}_{\rm meas}[\tfrac12\|\hat p-p\|_1]\le\varepsilon+\eta(n,d)$ (eq. (30)).
--
--   (iii) For this $\sigma$, every $n\ge1$, every measurement on $n$ copies and every estimator, consider the worst-case expected error for each of the two targets $\rho$ and $\sigma$, each against the inputs admissible for it. The larger of the two is at least $\varepsilon/2$.
--
--   (iv) Under the hypotheses of (ii), let $n\ge1$ and let $\eta^\star(n,d)$ be the minimax noiseless error. For every measurement and estimator, the worst-case error over all targets $\varsigma$ and their admissible inputs is at least $\max\{\varepsilon/2,\eta^\star(n,d)\}\ge\tfrac12(\varepsilon/2+\eta^\star(n,d))$ (eq. (31)).
--
--   The closing estimate $\eta^\star(n,d)=\Omega(\min\{d/\sqrt n,(d^2/n)^{1/4}\}/\log d)$ of eq. (31) is not part of this item.
--
--   Differences from the source:
--   - correction: (ii) 'If ρ has full rank and ε ≤ p_d' (d arbitrary), and (iii)–(iv) built on it → adds d ≥ 2; reason: false as printed for d = 1: then v_1 = v_d, σ = ρ and T(σ, ρ) = 0 ≠ ε for every ε ∈ (0, p_1] = (0, 1]; for d ≥ 2 the printed proof goes through unchanged; only d = 1 is excluded (DISPROOF.md)
--   - reading: '|v1⟩, |vd⟩ are eigenvectors of ρ for p1 and pd' → v_1, …, v_d an orthonormal eigenbasis along p (IsSortedEigenbasis), v_1 = v 0, v_d = v (d−1); reason: when p_1 = p_d (ρ = 1/d) two arbitrary unit eigenvectors may coincide and then T(σ, ρ) = 0; the proof's 'σ is diagonal in the eigenbasis of ρ' fixes the reading
--   - reading: (iv) 'the worst-case error over targets and admissible adversaries' → under the hypotheses of (ii) (ρ full rank, d ≥ 2, ε ≤ p_d), the supremum over all target states ς of the worst-case error against productClass n ς ε; reason: the ε/2 term is (iii), which needs (ii)'s σ; for ε large compared with the diameter of the spectrum simplex ε/2 exceeds every achievable error, so the hypotheses cannot be dropped
--   - correction: eq. (31) last estimate η⋆(n,d) = Ω(min{d/√n, (d²/n)^{1/4}}/log d) → not stated; reason: an inverted external copy-complexity bound (Wang via [BST26]) quoted without proof; read uniformly in n ≥ 1, d ≥ 2 it is false, since η⋆ ≤ 1 while (d²/n)^{1/4}/log d = √d/log d is unbounded at n = 1 (DISPROOF.md); excluded by the plan
--   - encoding: ε − η(n,d) ≤ sup over E ∈ C⊗_ε of E^{E(ρ^{⊗n})}_meas[...] ≤ ε + η(n,d) → every admissible input E(ρ^{⊗n}) (each Φ_i IsChannel with T(Φ_i ρ, ρ) ≤ ε) has value ≤ ε + η, and some admissible input has value ≥ ε − η; reason: a supremum is ≤ b iff every member is, and the lower bound is witnessed by σ^{⊗n} as in the proof; same instances
--   - encoding: indices k ∈ [d], rows 1..d, p_1, p_d → Fin d (0-based): Lean index k is the paper's k+1, index 0 is p_1; reason: relabeling
--   - encoding: every measurement on n copies and every estimator → every Protocol: an OperatorPOVM on a measurable outcome space in Type and a measurable estimator into ℝ^d; expectations as [0,∞]-valued lower integrals; reason: no finiteness of the outcome space is assumed; lower integrals need no integrability hypothesis and agree with the paper's expectations
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 20, p. 13

import Mathlib
import Definitions.hex_85.hex_21.Def_WSSRobust_Estimation

noncomputable section

open scoped Matrix ENNReal Topology ComplexOrder
open Filter MeasureTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

/-- Proposition 20 (Optimality of both terms in the noisy QSE precision bound),
arXiv:2610.03582v3, pp. 13–14, eqs. (29)–(31), for a state `ρ` on `ℂ^d` (`p = spec ρ`) and
`ε ≥ 0`.
(i) For every state `σ` with `T(σ, ρ) ≤ ε` and every `n ≥ 1`, `σ^{⊗n} = E(ρ^{⊗n})` for some
`E ∈ C⊗_ε`, and `E^{σ^{⊗n}}_meas[½‖p̂ − p‖₁] ≥ ½‖spec σ − p‖₁ − η(n, d)`.
(ii) If `ρ` has full rank, `d ≥ 2`, `ε ≤ p_d`, and `v_1, …, v_d` is an orthonormal eigenbasis of
`ρ` along `p`, then `σ = ρ + ε(|v_1⟩⟨v_1| − |v_d⟩⟨v_d|)` is a state with `T(σ, ρ) = ε` and
`½‖spec σ − p‖₁ = ε`, and for every `n ≥ 1`,
`ε − η(n, d) ≤ sup_{E ∈ C⊗_ε} E^{E(ρ^{⊗n})}_meas[½‖p̂ − p‖₁] ≤ ε + η(n, d)` (some admissible
input reaches the lower value, every admissible input obeys the upper one).
(iii) For this `σ`, every `n ≥ 1`, every measurement on `n` copies and every estimator: the
larger of the worst-case expected errors for the targets `ρ` and `σ`, each against the inputs
admissible for that target, is at least `ε/2`.
(iv) Under the hypotheses of (ii), for every `n ≥ 1` and every measurement and estimator, the
worst-case error over all targets `ς` and their admissible inputs is at least
`max{ε/2, η⋆(n, d)} ≥ ½(ε/2 + η⋆(n, d))`. -/
theorem proposition_20 {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ σ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix σ → traceDist σ ρ ≤ ε →
      ∀ n : ℕ, 1 ≤ n →
        piKron n σ ∈ productClass n ρ ε ∧
        tvDist (spec σ) (spec ρ) - eta n d ≤ expMeas (piKron n σ) (loss (spec ρ))) ∧
    (∀ (hd : 2 ≤ d) (v : Fin d → EuclideanSpace ℂ (Fin d)),
      ρ.PosDef → IsSortedEigenbasis ρ v → ε ≤ spec ρ ⟨d - 1, by omega⟩ →
      ∀ σ : Matrix (Fin d) (Fin d) ℂ, σ = ρ + (ε : ℂ) •
        (pureDensity (v ⟨0, by omega⟩) - pureDensity (v ⟨d - 1, by omega⟩)) →
      (IsDensityMatrix σ ∧ traceDist σ ρ = ε ∧ tvDist (spec σ) (spec ρ) = ε ∧
        ∀ n : ℕ, 1 ≤ n →
          (∃ ω ∈ productClass n ρ ε, ε - eta n d ≤ expMeas ω (loss (spec ρ))) ∧
          (∀ ω ∈ productClass n ρ ε, expMeas ω (loss (spec ρ)) ≤ ε + eta n d)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ P : Protocol d n,
        ENNReal.ofReal (ε / 2) ≤
          max (worstRisk P ρ (productClass n ρ ε)) (worstRisk P σ (productClass n σ ε))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ P : Protocol d n,
        max (ENNReal.ofReal (ε / 2)) (etaStar n d) ≤
            ⨆ ς : {ς : Matrix (Fin d) (Fin d) ℂ // IsDensityMatrix ς},
              worstRisk P ς.1 (productClass n ς.1 ε) ∧
          (ENNReal.ofReal (ε / 2) + etaStar n d) / 2 ≤
            max (ENNReal.ofReal (ε / 2)) (etaStar n d))) := by sorry

end WSSRobust
