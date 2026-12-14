-- Prove2me | Theorems.hex_82.hex_eb.Thm_NotMicrocrypt_lemma_5_2
-- name    : NotMicrocrypt.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:41.576739+00:00
-- url     : https://prove2.me/theorems/82eb441a-066a-5773-a12f-da758b53f3ed
-- title:
--   Lemma 5.2 (Outcome distribution) — $R_{\psi,q}(\alpha,\sigma,x,y)=\frac18|\psi(x)\sqrt{q(y)}+\sigma e^{-i\alpha}\sqrt{q(x)}\psi(y)|^2$
-- statement:
--   For a normalized $|\psi\rangle=\sum_x\psi(x)|x\rangle$ on a finite set $X$, a distribution $q$ and $(\alpha,\sigma,x,y)\in Z$, the Born-rule law of the controlled-swap measurement $M$ on $|\psi\rangle|q^+\rangle$ is
--   $$R_{\psi,q}(\alpha,\sigma,x,y)=\tfrac18\big|\psi(x)\sqrt{q(y)}+\sigma e^{-i\alpha}\sqrt{q(x)}\psi(y)\big|^2.\qquad(5)$$
--   In particular, for normalized $\psi_j,\psi_{k_0}$,
--   $$R_{\psi_j,p_{k_0}}(\alpha,\sigma,x,y)=\tfrac18\big|a_j(x)|a_{k_0}(y)|+\sigma e^{-i\alpha}|a_{k_0}(x)|a_j(y)\big|^2.\qquad(6)$$
--
--   Differences from the source:
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
--   - encoding: outcomes (α, σ, x, y) ∈ {0, π/2} × {−1, 1} × X × X → (a, s, x, y) ∈ Bool × Bool × X × X with α = alphaOf a, σ = sigmaOf s; reason: Lean convention; same outcomes
--   - generalization: (6) for members ψ_j, ψ_{k0} of the family → (6) for any normalized ψ_j, ψ_{k0}; reason: specializes to family members
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 5.2, p. 16

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 5.2 (Outcome distribution)**, arXiv:2609.30253v1, p. 16. For a normalized `|ψ⟩ = Σ_x ψ(x)|x⟩`,
a distribution `q` and `(α, σ, x, y) ∈ Z`,
`R_{ψ,q}(α, σ, x, y) = (1/8)|ψ(x)√q(y) + σ e^{−iα} √q(x) ψ(y)|²` (5), where `R_{ψ,q}` is the Born-rule
outcome law of the controlled-swap measurement `M` on `|ψ⟩|q⁺⟩`. In particular, for states
`ψ_j, ψ_{k0}`, `R_{j,k0}(α, σ, x, y) = (1/8)|a_j(x)|a_{k0}(y)| + σ e^{−iα}|a_{k0}(x)| a_j(y)|²` (6),
with `R_{j,k0} = R_{ψ_j, p_{k0}}`. Outcomes are encoded as `(a, s, x, y)` with `α = alphaOf a`,
`σ = sigmaOf s`. -/
theorem lemma_5_2 {X : Type} [Fintype X] [DecidableEq X] :
    (∀ (ψ : X → ℂ) (q : X → ℝ), IsUnitVec ψ → IsDist q → ∀ (a s : Bool) (x y : X),
      R ψ q (a, s, x, y) = (1 / 8) * ‖ψ x * (Real.sqrt (q y) : ℂ) +
        (sigmaOf s : ℂ) * Complex.exp (-((alphaOf a : ℂ) * Complex.I)) * (Real.sqrt (q x) : ℂ) * ψ y‖ ^ 2) ∧
    (∀ (ψj ψk0 : X → ℂ), IsUnitVec ψj → IsUnitVec ψk0 → ∀ (a s : Bool) (x y : X),
      R ψj (basisDist ψk0) (a, s, x, y) = (1 / 8) * ‖ψj x * ((‖ψk0 y‖ : ℝ) : ℂ) +
        (sigmaOf s : ℂ) * Complex.exp (-((alphaOf a : ℂ) * Complex.I)) * ((‖ψk0 x‖ : ℝ) : ℂ) * ψj y‖ ^ 2) := by sorry

end NotMicrocrypt
