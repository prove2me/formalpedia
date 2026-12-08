-- Prove2me | Theorems.hex_b7.hex_0a.Thm_WSSRobust_corollary_32
-- name    : WSSRobust.corollary_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:51:41.119494+00:00
-- url     : https://prove2.me/theorems/b70a53b8-8702-56e9-8729-2859c898f834
-- title:
--   Corollary 32 (special cases of Theorem 31): register-dependent budgets, corrupted registers, global budget, mixtures, Wasserstein almost-i.i.d. sources
-- statement:
--   Let $\rho$ be a state, $p=\operatorname{spec}\rho$ and $L=\tfrac12\|\hat p-p\|_1$. For every $n\ge1$:
--
--   1. If $\omega=\bigotimes_i\sigma_i$ with $T(\sigma_i,\rho)\le\varepsilon_i$, then $\mathbb E^\omega_{\rm meas}[L]\le\eta(n,d)+\frac1n\sum_i\varepsilon_i$.
--   2. If the reduced state of $\omega$ on a set $S$ of $n-r$ registers is $\rho^{\otimes(n-r)}$, with the other $r$ registers arbitrary and possibly entangled, then $\mathbb E^\omega_{\rm meas}[L]\le\eta(n,d)+2r/n$. If moreover $\omega=\bigotimes_i\sigma_i$ with $\sigma_i=\rho$ for $i\in S$, then $\mathbb E^\omega_{\rm meas}[L]\le\eta(n,d)+r/n$.
--   3. If $T(\omega,\rho^{\otimes n})\le\theta$, then $\mathbb E^\omega_{\rm meas}[L]\le\eta(n,d)+\theta$.
--   4. If $\omega$ is a convex combination of states each within $W_1$-distance $n\varepsilon$ of $\rho^{\otimes n}$, then $\mathbb E^\omega_{\rm meas}[L]\le\eta(n,d)+\varepsilon$.
--   5. If states $\omega_n$ on $(\mathbb C^d)^{\otimes n}$ satisfy $\frac1n\|\omega_n-\rho^{\otimes n}\|_{W_1}\to0$, then $\mathbb E^{\omega_n}_{\rm meas}[L]\to0$, and $\mathbb E^{\omega_n}_{\rm meas}[L]\le2\max\{\eta(n,d),\frac1n\|\omega_n-\rho^{\otimes n}\|_{W_1}\}$ for $n\ge1$.
--
--   Differences from the source:
--   - reading: 'Wasserstein almost-i.i.d. source along ρ in the sense of [GDDL26, Def. 7], i.e. (1/n)‖ω_n − ρ^{⊗n}‖_{W1} → 0' → a sequence of states ω_n with (1/n)‖ω_n − ρ^{⊗n}‖_{W1} → 0; reason: the paper's own 'i.e.' gloss of the external definition
--   - reading: 'at rate max{η(n,d), ε_W(ω_n)} up to a factor 2' → E^{ω_n}[L] ≤ 2·max{η(n,d), (1/n)‖ω_n − ρ^{⊗n}‖_{W1}} for every n ≥ 1; reason: the rate statement read as the explicit bound behind it (eq. (42) and a + b ≤ 2 max(a, b))
--   - encoding: 'ω agrees with ρ^{⊗n} on n − r registers' → the reduced state of ω on a set S of registers equals ρ^{⊗S}, with r = |complement of S|; reason: the paper's notion made explicit (pitfall in the brief)
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Corollary 32, p. 17

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Corollary 32 (Special cases), arXiv:2610.03582v3, p. 17, with `L = ½‖p̂ − p‖₁`,
`p = spec ρ`, `n ≥ 1`:
(i) `ω = ⊗_i σ_i` with `T(σ_i, ρ) ≤ ε_i` gives `E^ω_meas[L] ≤ η(n, d) + (1/n) Σ_i ε_i`;
(ii) if the reduced state of `ω` on a set `S` of `n − r` registers is `ρ^{⊗(n−r)}` (the other `r`
registers arbitrary, possibly entangled), `E^ω_meas[L] ≤ η(n, d) + 2r/n`; if moreover
`ω = ⊗_i σ_i` with `σ_i = ρ` on `S`, `E^ω_meas[L] ≤ η(n, d) + r/n`;
(iii) `T(ω, ρ^{⊗n}) ≤ θ` gives `E^ω_meas[L] ≤ η(n, d) + θ`;
(iv) a convex combination of states each within `W1`-distance `nε` of `ρ^{⊗n}` has
`E^ω_meas[L] ≤ η(n, d) + ε`;
(v) for a sequence of states `ω_n` on `(ℂ^d)^{⊗n}` with `(1/n)‖ω_n − ρ^{⊗n}‖_{W1} → 0`,
`E^{ω_n}_meas[L] → 0`, at rate `max{η(n, d), (1/n)‖ω_n − ρ^{⊗n}‖_{W1}}` up to a factor `2`. -/
theorem corollary_32 {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ) :
    (∀ n : ℕ, 1 ≤ n →
      (∀ (σ : Fin n → Matrix (Fin d) (Fin d) ℂ) (εs : Fin n → ℝ),
        (∀ i, IsDensityMatrix (σ i)) → (∀ i, traceDist (σ i) ρ ≤ εs i) →
        expMeas (prodState σ) (loss (spec ρ)) ≤ eta n d + (∑ i, εs i) / n) ∧
      (∀ (S : Finset (Fin n)) (ω : Op d n), IsDensityMatrix ω → marginalOn S ω = powerOn S ρ →
        expMeas ω (loss (spec ρ)) ≤ eta n d + 2 * (Sᶜ.card : ℝ) / n) ∧
      (∀ (S : Finset (Fin n)) (σ : Fin n → Matrix (Fin d) (Fin d) ℂ),
        (∀ i, IsDensityMatrix (σ i)) → (∀ i ∈ S, σ i = ρ) →
        expMeas (prodState σ) (loss (spec ρ)) ≤ eta n d + (Sᶜ.card : ℝ) / n) ∧
      (∀ (ω : Op d n) (θ : ℝ), IsDensityMatrix ω → traceDist ω (piKron n ρ) ≤ θ →
        expMeas ω (loss (spec ρ)) ≤ eta n d + θ) ∧
      (∀ (ε : ℝ) (m : ℕ) (w : Fin m → ℝ) (ωs : Fin m → Op d n),
        (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        (∀ k, IsDensityMatrix (ωs k) ∧ w1Dist (ωs k) (piKron n ρ) ≤ n * ε) →
        expMeas (∑ k, (w k : ℂ) • ωs k) (loss (spec ρ)) ≤ eta n d + ε)) ∧
    (∀ ωs : (n : ℕ) → Op d n, (∀ n, IsDensityMatrix (ωs n)) →
      Tendsto (fun n : ℕ => w1Dist (ωs n) (piKron n ρ) / n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => expMeas (ωs n) (loss (spec ρ))) atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → expMeas (ωs n) (loss (spec ρ)) ≤
        2 * max (eta n d) (w1Dist (ωs n) (piKron n ρ) / n)) := by sorry

end WSSRobust
