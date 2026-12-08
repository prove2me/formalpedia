-- Prove2me | Theorems.hex_93.hex_07.Thm_DiasRalphCVRepeater_teleported_coherent_state
-- name    : DiasRalphCVRepeater.teleported_coherent_state
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:04.018308+00:00
-- url     : https://prove2.me/theorems/9307d7b1-1435-5696-aa08-61fd9af7fc2c
-- title:
--   Teleported coherent state, eqs. (16)-(19) (corrected: the unimodular factor $e^{(\bar\beta\alpha-\beta\bar\alpha)/2}$ of $D(-\beta)|\alpha\rangle$)
-- statement:
--   Let $\chi\in[0,1)$.
--
--   1. For every $\psi\in\ell^2$ and every outcome $\beta\in\mathbb C$, the conditional state (14) is
--   $$|\psi(\beta)\rangle=\sqrt{\tfrac{1-\chi^2}{\pi}}\sum_n\chi^n\langle n|D(-\beta)|\psi\rangle\,|n\rangle\qquad(16).$$
--   2. For all $\alpha,\beta\in\mathbb C$: $\langle n|D(-\beta)|\alpha\rangle=e^{(\bar\beta\alpha-\beta\bar\alpha)/2}\,e^{-|\alpha-\beta|^2/2}\frac{(\alpha-\beta)^n}{\sqrt{n!}}$.
--   3. For the coherent input $|\alpha\rangle$:
--   $$|\psi(\beta)\rangle=e^{(\bar\beta\alpha-\beta\bar\alpha)/2}\sqrt{\tfrac{1-\chi^2}{\pi}}\,e^{\frac12|\alpha-\beta|^2(\chi^2-1)}\,|\chi(\alpha-\beta)\rangle .$$
--
--   Differences from the source:
--   - correction: (17) ⟨n|D(−β₁)|α⟩ = ⟨n|α − β₁⟩, and (18)-(19) without a phase → ⟨n|D(−β)|α⟩ = e^{(β̄α − βᾱ)/2}⟨n|α − β⟩, and the conditional state (19) carries the same factor; reason: the paper's own Weyl relation (32) gives D(−β)D(α) = e^{(β̄α − βᾱ)/2}D(α − β). Counterexample to the printed (17): n = 0, α = 1, β = i gives ⟨0|D(−i)|1⟩_coh = e^{−i}e^{−1}, not e^{−1}. The factor is unimodular and constant in n, so P (27) and V (29) are unchanged
--   - encoding: |β⟩_AR of (13), a non-normalisable vector, and the partial inner product (14) → coefficients (1/√π)⟨a|D(β)|r⟩ and the coefficientwise partial inner product ∑_a∑_r conj(⟨a,r|β⟩)ψ_a⟨r,b|χ⟩; reason: this is the paper's expansion (15); the same conditional state
--   - encoding: single-mode states and operators on the Fock space l²(ℕ); D(γ) = exp(γa† − γ̄a) → coefficient vectors ℕ → ℂ in the number basis; D(γ) through the published Fock matrix Dependency50.P39.displacementMatrix (normal-ordered, D(γ)|0⟩ = |γ⟩), coherent states through Dependency50.P39.coherentCoefficient; reason: the number basis is an orthonormal basis of l²; same states and operators, no photon-number cutoff
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Teleported coherent state, eqs. (17)-(19) (p. 6, unlabelled), p. 6

import Mathlib
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
import Definitions.hex_7e.hex_2d.Def_DiasRalphCVRepeater_Teleport

open scoped ComplexConjugate

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eqs. (16)-(19) (p. 6), corrected by the phase of `D(−β)|α⟩`:
for `χ ∈ [0,1)`,
(a) for every `ψ ∈ ℓ²` and `β ∈ ℂ`, the conditional state (14) is
  `|ψ(β)⟩ = √((1−χ²)/π) ∑ₙ χⁿ ⟨n|D(−β)|ψ⟩ |n⟩` (16);
(b) `⟨n|D(−β)|α⟩ = e^{(β̄α − βᾱ)/2} ⟨n|α − β⟩` (17, with the unimodular factor);
(c) for the coherent input `|α⟩`,
  `|ψ(β)⟩ = e^{(β̄α − βᾱ)/2} √((1−χ²)/π) e^{½|α−β|²(χ²−1)} |χ(α − β)⟩` (19, with the factor). -/
theorem teleported_coherent_state (χ : ℝ) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) :
    (∀ (β : ℂ) (ψ : ℕ → ℂ), Summable (fun n => ‖ψ n‖ ^ 2) →
      condState χ β ψ =
        fun n => ((Real.sqrt ((1 - χ ^ 2) / Real.pi) * χ ^ n : ℝ) : ℂ) * displace (-β) ψ n) ∧
    (∀ α β : ℂ, displace (-β) (coherent α) =
      fun n => Complex.exp ((conj β * α - β * conj α) / 2) * coherent (α - β) n) ∧
    (∀ α β : ℂ, condState χ β (coherent α) =
      fun n => Complex.exp ((conj β * α - β * conj α) / 2) *
        ((Real.sqrt ((1 - χ ^ 2) / Real.pi) *
          Real.exp ((1 / 2) * Complex.normSq (α - β) * (χ ^ 2 - 1)) : ℝ) : ℂ) *
        coherent ((χ : ℂ) * (α - β)) n) := by sorry

end DiasRalphCVRepeater
