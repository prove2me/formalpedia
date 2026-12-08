-- Prove2me | Theorems.hex_a6.hex_28.Thm_AdessoDattaDiscord_std_form_min
-- name    : AdessoDattaDiscord.std_form_min
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:59.033654+00:00
-- url     : https://prove2.me/theorems/a628c729-c0a1-55ad-937f-d95a64b11370
-- title:
--   Minimization of det ε in standard form (p. 2) (corrected: λ = 1 is stationary only when d = ±c)
-- statement:
--   Let $\mathrm{std}(a,b,c,d)$ be a physical standard-form CM with $c\ge|d|$, and $E(\lambda,\theta)$, $\lambda_2$, $\delta$ as displayed on p. 2.
--
--   1. For every $\lambda>0$ and $\theta$, $\det\varepsilon=E(\lambda,\theta)$ for the seed $\sigma_0=R(\theta)\,\mathrm{diag}\{\lambda,1/\lambda\}R^T(\theta)$.
--   2. At $\lambda=1$ (seed $\sigma_0=\mathbb 1$ for every $\theta$): $\partial_\theta E(1,\theta)=0$ and $\partial_\lambda E(1,\theta)=a(c^2-d^2)\cos2\theta/(b+1)^2$. If $d\ne\pm c$, the point $(1,\theta)$ is neither a local minimum nor a local maximum of $E$, for every $\theta$.
--   3. If $ab^2c^2-(a+bc^2)d^2\ne0$, the zeros of $\partial_\lambda E(\cdot,0)$ (away from the poles $\lambda=-b,-1/b$) are one negative number and $\lambda_2$, and $\lambda_2\ge0\iff\delta\ge0$. If $\lambda_2>0$, it is a local minimum of $E(\cdot,0)$.
--   4. If $ab^2c^2-(a+bc^2)d^2\ne0$, then $E(1,0)\ge E(\lambda_2,0)$, with equality iff $d=\pm c$. Moreover $E(\lambda_2,0)\le E(0,0)$.
--   5. $\inf_{\lambda>0,\theta}E(\lambda,\theta)$ equals $E(\lambda_2,0)$ if $\delta\ge0$ and $E(0,0)$ otherwise.
--
--   Differences from the source:
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - correction: λ = 1 (σ₀ = 𝟙, regardless of θ) is a stationary point of E and a saddle point except when d = ±c → ∂_θE(1, θ) = 0 and ∂_λE(1, θ) = a(c² − d²)cos 2θ/(b + 1)² (stationary for every θ iff d = ±c); for d ≠ ±c, (1, θ) is neither a local minimum nor a local maximum of E; reason: false as printed for c > |d|: the cos 2θ term of E is odd under λ ↦ 1/λ, so its λ-derivative at λ = 1 is a(c² − d²)cos 2θ/(b+1)² ≠ 0 (e.g. a = 3, b = 2, c = 1.5, d = −0.7: ∂_λE(1, 0) = 0.5867, checked numerically against det ε); the strongest true statement keeps the conclusion that σ₀ = 𝟙 is no local extremum unless d = ±c; excluded cases: none (the stationarity claim is replaced by the exact derivative)
--   - correction: 'one of its roots is always negative; the other root is λ₂ … acceptable provided λ₂ ≥ 0, that is when δ ≥ 0' (λ₂'s formula, its denominator ab²c² − (a + bc²)d² unrestricted) → root structure, λ₂ ≥ 0 ↔ δ ≥ 0, and E(1, 0) ≥ E(λ₂, 0) with equality iff d = ±c stated when ab²c² − (a + bc²)d² ≠ 0; λ₂ := 1 when d = ±c; reason: the displayed λ₂ is undefined where its denominator vanishes; on physical CMs this occurs for γ = 0 (c = d = 0) and for pure two-mode squeezed vacua (a = b, c = −d = √(a² − 1)), where E is constant in λ and ∂_λE ≡ 0, so 'the quadratic has one negative root and λ₂' fails there; at d = ±c the quadratic is lead·(λ² − 1) with roots ±1 and λ₂ = 1 (the heterodyne point the paper names). Excluded cases: the vanishing-denominator set (numerically only c = 0 or pure states, 110699 random physical CMs)
--   - reading: λ ≥ 0 for the seeds R(θ)diag{λ, 1/λ}Rᵀ(θ); the potential minimum 'at λ → 0, θ = 0' → seeds with λ > 0; E(0, 0) is the displayed rational function at λ = 0 (its λ → 0⁺ limit); reason: λ = 0 is the homodyne limit, not a state; δ is printed with c₁, c₂ for the standard-form c, d (notation)
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Minimization of det ε in standard form (p. 2), p. 2

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_46.hex_75.Def_AdessoDattaDiscord_Emin

open Matrix

namespace AdessoDattaDiscord

/-- Minimization of `det ε` in standard form (arXiv:1003.4979v2, p. 2; corrected at the identity
seed). For a physical standard-form CM `std a b c d` with `c ≥ |d|`:
(i) `det ε = E(λ, θ)` for the seed `R(θ)diag{λ, 1/λ}Rᵀ(θ)`, `λ > 0`;
(ii) at `λ = 1` (seed `𝟙`): `∂_θE(1, θ) = 0` and `∂_λE(1, θ) = a(c² − d²)cos 2θ/(b + 1)²`, so
`λ = 1` is stationary for every `θ` iff `d = ±c`; unless `d = ±c` it is no local extremum of `E`;
(iii) if the denominator of `λ₂` is non-zero, the roots of `∂_λE(·, 0) = 0` are a negative number
and `λ₂`, and `λ₂ ≥ 0 ↔ δ ≥ 0`; `λ₂ > 0` is a local minimum of `E(·, 0)`;
(iv) `E(1, 0) ≥ E(λ₂, 0)` with equality iff `d = ±c`, and `E(λ₂, 0) ≤ E(0, 0)`;
(v) `inf_{λ > 0, θ} E = E(λ₂, 0)` if `δ ≥ 0` and `E(0, 0)` otherwise. -/
theorem std_form_min (a b c d : ℝ) (hphys : IsPhysical (std a b c d)) (hcd : |d| ≤ c) :
    (∀ l θ : ℝ, 0 < l →
      (condCM (std a b c d) (squeezedSeed l θ)).det = Estd a b c d l θ) ∧
    (∀ θ : ℝ, HasDerivAt (fun t => Estd a b c d 1 t) 0 θ ∧
      HasDerivAt (fun l => Estd a b c d l θ)
        (a * (c ^ 2 - d ^ 2) * Real.cos (2 * θ) / (b + 1) ^ 2) 1) ∧
    ((d ≠ c ∧ d ≠ -c) → ∀ θ : ℝ,
      ¬ IsLocalMin (fun p : ℝ × ℝ => Estd a b c d p.1 p.2) (1, θ) ∧
      ¬ IsLocalMax (fun p : ℝ × ℝ => Estd a b c d p.1 p.2) (1, θ)) ∧
    (a * b ^ 2 * c ^ 2 - (a + b * c ^ 2) * d ^ 2 ≠ 0 →
      (∃ μ : ℝ, μ < 0 ∧ ∀ l : ℝ, b + l ≠ 0 → 1 + b * l ≠ 0 →
        (deriv (fun x => Estd a b c d x 0) l = 0 ↔ l = μ ∨ l = lambda2 a b c d)) ∧
      (0 ≤ lambda2 a b c d ↔ 0 ≤ deltaStd a b c d)) ∧
    (0 < lambda2 a b c d → IsLocalMin (fun l => Estd a b c d l 0) (lambda2 a b c d)) ∧
    (a * b ^ 2 * c ^ 2 - (a + b * c ^ 2) * d ^ 2 ≠ 0 →
      Estd a b c d (lambda2 a b c d) 0 ≤ Estd a b c d 1 0 ∧
      (Estd a b c d 1 0 = Estd a b c d (lambda2 a b c d) 0 ↔ d = c ∨ d = -c)) ∧
    Estd a b c d (lambda2 a b c d) 0 ≤ Estd a b c d 0 0 ∧
    sInf {x | ∃ l θ : ℝ, 0 < l ∧ x = Estd a b c d l θ} =
      if 0 ≤ deltaStd a b c d then Estd a b c d (lambda2 a b c d) 0 else Estd a b c d 0 0 := by sorry

end AdessoDattaDiscord
