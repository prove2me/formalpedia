-- Prove2me | Theorems.hex_6c.hex_29.Thm_WSSRobust_proposition_47
-- name    : WSSRobust.proposition_47
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:08.648592+00:00
-- url     : https://prove2.me/theorems/6c29efc3-9ceb-52f2-80c5-95fb2f1d1c05
-- title:
--   Proposition 47 (variance of the outcome under any product input): $\operatorname{Var}(f(\lambda))\le n\Delta(f)^2$
-- statement:
--   Let $n\ge1$, $\rho$ a state and $L=\tfrac12\|\lambda/n-\operatorname{spec}\rho\|_1$.
--
--   - For every product state $\omega=\bigotimes_i\sigma_i$, with no assumption on the $\sigma_i$, and every real $f$ of the outcome, $\operatorname{Var}^\omega_{\rm meas}(f(\lambda))\le n\Delta(f)^2$ (eq. (57)).
--   - In particular $\operatorname{Var}^\omega_{\rm meas}(\lambda_k/n)\le1/n$ for each $k$, and $\operatorname{Var}^\omega_{\rm meas}(L)\le1/n$.
--   - For every $\delta>0$, $\Pr^\omega_{\rm meas}[L>\frac1n\sum_iT(\sigma_i,\rho)+\eta(n,d)+\delta]\le1/(n\delta^2)$.
--   - For an admissible product input ($T(\sigma_i,\rho)\le\varepsilon$), $\Pr^\omega_{\rm meas}[L>\varepsilon+\eta(n,d)+\delta]\le1/(n\delta^2)$ (eq. (58)).
--
--   Differences from the source: none.
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 47, p. 25

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Proposition 47 (Variance of the outcome under any product input), arXiv:2610.03582v3, p. 25,
eqs. (57)–(58). For every product state `ω = ⊗_i σ_i` (no assumption on the `σ_i`) and every real
function `f` of the outcome, `Var^ω_meas(f(λ)) ≤ n ∆(f)²`; in particular
`Var^ω_meas(λ_k/n) ≤ 1/n` for each `k` and `Var^ω_meas(L) ≤ 1/n` (`L = ½‖λ/n − p‖₁`,
`p = spec ρ`). Consequently, for an admissible product input (`T(σ_i, ρ) ≤ ε`) and every `δ > 0`,
`Pr^ω_meas[L > ε + η(n, d) + δ] ≤ 1/(nδ²)`, and for a general product input the same holds with
`ε` replaced by `(1/n) Σ_i T(σ_i, ρ)`. -/
theorem proposition_47 {d n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) :
    (∀ σ : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsDensityMatrix (σ i)) →
      (∀ f : Partition d n → ℝ, varMeas (prodState σ) f ≤ n * oneBoxVariation f ^ 2) ∧
      (∀ k : Fin d, varMeas (prodState σ) (fun lam => estimate lam k) ≤ 1 / (n : ℝ)) ∧
      varMeas (prodState σ) (loss (spec ρ)) ≤ 1 / (n : ℝ) ∧
      (∀ δ : ℝ, 0 < δ →
        probMeas (prodState σ)
            (fun lam => (∑ i, traceDist (σ i) ρ) / n + eta n d + δ < loss (spec ρ) lam) ≤
          1 / (n * δ ^ 2))) ∧
    (∀ ε : ℝ, 0 ≤ ε → ∀ σ : Fin n → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, IsDensityMatrix (σ i)) → (∀ i, traceDist (σ i) ρ ≤ ε) →
      ∀ δ : ℝ, 0 < δ →
        probMeas (prodState σ) (fun lam => ε + eta n d + δ < loss (spec ρ) lam) ≤
          1 / (n * δ ^ 2)) := by sorry

end WSSRobust
