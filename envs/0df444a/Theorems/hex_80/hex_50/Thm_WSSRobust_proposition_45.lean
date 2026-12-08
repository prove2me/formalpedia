-- Prove2me | Theorems.hex_80.hex_50.Thm_WSSRobust_proposition_45
-- name    : WSSRobust.proposition_45
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:08.596941+00:00
-- url     : https://prove2.me/theorems/8050dfcb-eca2-5375-830b-933f19c6beb5
-- title:
--   Proposition 45 (deviation bound for a fixed product input): $\Pr[L>\delta+w]\le a(n,d)e^{-2n\delta^2}+\varepsilon/w$
-- statement:
--   There is an absolute constant $c>0$ such that the following holds for all $n\ge1$, $d$, states $\rho$ ($L(\lambda)=\tfrac12\|\lambda/n-\operatorname{spec}\rho\|_1$) and $\varepsilon\ge0$.
--
--   - Every admissible product input $\omega=\bigotimes_i\sigma_i$ ($T(\sigma_i,\rho)\le\varepsilon$) satisfies, for every $w\in(0,1]$ and $\delta>0$, $\Pr^\omega_{\rm meas}[L>\delta+w]\le(n+1)^{c\,d^2}e^{-2n\delta^2}+\varepsilon/w$ (eq. (53)).
--   - Every input state $\omega$ satisfies the same bound with $\varepsilon$ replaced by $\varepsilon_W(\omega)=\frac1n\|\omega-\rho^{\otimes n}\|_{W_1}$.
--
--   Differences from the source:
--   - reading: a(n,d) = (n+1)^{O(d²)}, the prefactor of Theorem 3 → one existential absolute constant, quantified before n, d and every other variable; reason: the paper's O(·) is uniform in n and d; an absolute constant is its strongest reading
--   - encoding: a(n,d) = (n+1)^{O(d²)} → (n+1)^{c·d²} with the existential absolute c; reason: the source's prefactor is of this form
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 45, p. 25

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Proposition 45 (Deviation bound for a fixed product input), arXiv:2610.03582v3, p. 25,
eq. (53). There is an absolute constant `c > 0` (the exponent of the prefactor
`a(n, d) = (n + 1)^{O(d²)}` of the Keyl–Werner bound, Theorem 3) such that for all `n ≥ 1`, `d`,
states `ρ` (`p = spec ρ`, `L(λ) = ½‖λ/n − p‖₁`) and `ε ≥ 0`: every admissible product input
`ω = ⊗_i σ_i` (`T(σ_i, ρ) ≤ ε`) satisfies, for every `w ∈ (0, 1]` and `δ > 0`,
`Pr^ω_meas[L > δ + w] ≤ (n + 1)^{c d²} e^{−2nδ²} + ε/w`; and every input `ω` satisfies the same
bound with `ε` replaced by `ε_W(ω) = (1/n)‖ω − ρ^{⊗n}‖_{W1}`. -/
theorem proposition_45 :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n : ℕ), 1 ≤ n → ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      (∀ ε : ℝ, 0 ≤ ε → ∀ σ : Fin n → Matrix (Fin d) (Fin d) ℂ,
        (∀ i, IsDensityMatrix (σ i)) → (∀ i, traceDist (σ i) ρ ≤ ε) →
        ∀ w δ : ℝ, 0 < w → w ≤ 1 → 0 < δ →
          probMeas (prodState σ) (fun lam => δ + w < loss (spec ρ) lam) ≤
            ((n : ℝ) + 1) ^ (c * (d : ℝ) ^ 2) * Real.exp (-2 * n * δ ^ 2) + ε / w) ∧
      (∀ ω : Op d n, IsDensityMatrix ω →
        ∀ w δ : ℝ, 0 < w → w ≤ 1 → 0 < δ →
          probMeas ω (fun lam => δ + w < loss (spec ρ) lam) ≤
            ((n : ℝ) + 1) ^ (c * (d : ℝ) ^ 2) * Real.exp (-2 * n * δ ^ 2) +
              (w1Dist ω (piKron n ρ) / n) / w) := by sorry

end WSSRobust
