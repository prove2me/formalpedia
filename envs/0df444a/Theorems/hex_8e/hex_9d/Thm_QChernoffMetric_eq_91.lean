-- Prove2me | Theorems.hex_8e.hex_9d.Thm_QChernoffMetric_eq_91
-- name    : QChernoffMetric.eq_91
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:03.28857+00:00
-- url     : https://prove2.me/theorems/8e9d7450-e1ad-5309-b314-8cc60ec4bda7
-- title:
--   Eq. (91) — quantum Chernoff bound of single-mode Gaussian states (corrected: exponent sign and $\tilde\Gamma_1=\gamma_{(1-s)\beta_1}S S^t$)
-- statement:
--   Let $\rho(\beta,\xi,r,\phi)=\mathcal D(\xi)^\dagger\mathcal S(r,\phi)^\dagger\rho_\beta\mathcal S(r,\phi)\mathcal D(\xi)$ (Eq. (86)) with $\rho_\beta=(1-e^{-\beta})\sum_ne^{-\beta n}|n\rangle\langle n|$, $\beta>0$; the displacement and squeezing unitaries exist for all parameters. (i) (Eq. (88)) $\rho(\beta,\xi,r,\phi)^s=N_{\beta,s}\,\rho(s\beta,\xi,r,\phi)$ for $s>0$, $N_{\beta,s}=(1-e^{-\beta})^s/(1-e^{-\beta s})$. (ii) For $\rho_i=\rho(\beta_i,\xi_i,r_i,\phi_i)$ and $s\in(0,1)$,
--   $$Q_s=\mathrm{tr}(\rho_0^s\rho_1^{1-s})=2N_{\beta_0,s}N_{\beta_1,1-s}[\det(\tilde\Gamma_0+\tilde\Gamma_1)]^{-1/2}e^{-\delta^t(\tilde\Gamma_0+\tilde\Gamma_1)^{-1}\delta},$$
--   $\tilde\Gamma_0=\gamma_{s\beta_0}S_{r_0,\phi_0}S_{r_0,\phi_0}^t$, $\tilde\Gamma_1=\gamma_{(1-s)\beta_1}S_{r_1,\phi_1}S_{r_1,\phi_1}^t$, $\gamma_\beta=\coth(\beta/2)$, $S_{r,\phi}=O_\phi D_rO_\phi^t$, $\delta=\xi_0-\xi_1$. (iii) $Q=\inf_{s}Q_s$.
--
--   Differences from the source:
--   - correction: Q_s = 2N_{β₀,s}N_{β₁,1−s}[det(Γ̃₀ + Γ̃₁)]^{−1/2} e^{+δᵗ(Γ̃₀+Γ̃₁)^{−1}δ} (printed exponent sign) → e^{−δᵗ(Γ̃₀+Γ̃₁)^{−1}δ}; reason: evidence: (90), from which (91) is derived, has e^{−δᵗ(Γ_A+Γ_B)^{−1}δ}, and so do (92) and (94); as printed Q_s → ∞ as |δ| → ∞ (e.g. β₀ = β₁, r₀ = r₁ = 0), contradicting Q_s ≤ 1; excluded cases: none
--   - correction: Γ̃ᵢ = γ_{sβᵢ} S_{rᵢ,φᵢ}S_{rᵢ,φᵢ}ᵗ for i = 0, 1 → Γ̃₀ = γ_{sβ₀}S_{r₀,φ₀}S_{r₀,φ₀}ᵗ, Γ̃₁ = γ_{(1−s)β₁}S_{r₁,φ₁}S_{r₁,φ₁}ᵗ; reason: evidence: by (88) ρ₁^{1−s} = N_{β₁,1−s} ρ((1−s)β₁, ξ₁, r₁, φ₁), whose covariance is γ_{(1−s)β₁}S Sᵗ; (93) and (95) use γ_{(1−s)β}; excluded cases: none
--   - correction: squeezing operator S(r, φ) = exp[(r/2)(e^{−i2φ}a² − e^{i2φ}(a†)²)] (p. 14), stated to induce S_{r,φ} = O_φ D_r O_φᵗ (Eq. (87)) → S(r, φ) is the unitary with S†aS = a cosh r − e^{−2iφ} a† sinh r, i.e. exp[(r/2)(e^{2iφ}a² − e^{−2iφ}(a†)²)], so that ρ(β, ξ, r, φ) has covariance matrix γ_β O_φ D_{2r} O_φᵗ; reason: evidence: with the printed operator, S†q̂S ≈ q̂ − r(q̂ cos 2φ + p̂ sin 2φ), so S†ρ_βS has covariance γ_β(𝟙 + 2r[[cos 2φ, sin 2φ], [sin 2φ, −cos 2φ]]) + O(r²) = γ_β O_{−φ}D_{2r}O_{−φ}ᵗ, while (87) and every formula of Sec. VII ((91)-(102)) use γ_β O_φ D_{2r} O_φᵗ; flipping the sign of φ in the operator restores (87); excluded cases: none
--   - encoding: D(u) = exp[i(u₂q̂ − u₁p̂)], S(r, φ) exponentials of unbounded operators on the Fock space; ρ^s, tr for trace-class operators → Fock space ℓ²(ℕ); D, S unitaries characterized by their Heisenberg relations a D = D(a + (u₁ + iu₂)/√2), a S = S(a cosh r − e^{−2iφ}a† sinh r) in Fock matrix elements (unique up to a phase, which cancels in ρ); ρ^s by the continuous functional calculus; tr A = Σ_n ⟨n|A|n⟩; reason: these relations are the defining Heisenberg actions of the paper's unitaries; existence is asserted in clause (o) of eq_91; same states
--   - encoding: displacement vector ξ of ρ(β, ξ, r, φ) (Eqs. (84), (86)) → ρ(β, ξ, r, φ) := D(ξ)† S† ρ_β S D(ξ) literally (Eq. (86)), whose mean quadrature vector is −ξ under the convention of (84); reason: every formula depends on the displacements only through δ ↦ δᵗMδ (quadratic), so the sign is immaterial
--   - reading: (88) "any power ρ^s of any Gaussian state" → s > 0; reason: ρ^0 = 𝟙 is not a state and N_{β,0} is undefined
--   - encoding: Q = min_s Q_s → QchernOp = ⨅ over s ∈ [0,1] equals ⨅ over s ∈ (0,1) of the closed form; reason: footnote 3 (infimum); the closed form holds on (0,1)
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (91), p. 14

import Mathlib
import Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian

open Matrix Filter Topology

namespace QChernoffMetric

/-- **Eq. (91)** — quantum Chernoff bound of single-mode Gaussian states
(arXiv:0708.2343v2, p. 14; corrected exponent sign and `Γ̃₁`).

(o) Displacement unitaries `D(u)` and squeezing unitaries `S(r, φ)` (characterized by their
Heisenberg relations on the Fock basis) exist for all parameters, so `ρ(β, ξ, r, φ) =
D(ξ)†S(r,φ)†ρ_βS(r,φ)D(ξ)` (Eq. (86)) is well defined.

(i) Eq. (88): for `β > 0` and `s > 0`, `ρ(β, ξ, r, φ)^s = N_{β,s} ρ(sβ, ξ, r, φ)`,
`N_{β,s} = (1 − e^{−β})^s/(1 − e^{−βs})`.

(ii) For `ρᵢ = ρ(βᵢ, ξᵢ, rᵢ, φᵢ)`, `βᵢ > 0`, and `s ∈ (0,1)`:
`Q_s = tr(ρ₀^s ρ₁^{1−s}) = 2 N_{β₀,s} N_{β₁,1−s} [det(Γ̃₀ + Γ̃₁)]^{−1/2} exp(−δᵗ(Γ̃₀ + Γ̃₁)⁻¹δ)`, with
`Γ̃₀ = γ_{sβ₀} S_{r₀,φ₀}S_{r₀,φ₀}ᵗ`, `Γ̃₁ = γ_{(1−s)β₁} S_{r₁,φ₁}S_{r₁,φ₁}ᵗ`, `δ = ξ₀ − ξ₁`
(printed: exponent `+δᵗ(Γ̃₀ + Γ̃₁)⁻¹δ` and `Γ̃ᵢ = γ_{sβᵢ}…` for both `i`);

(iii) the quantum Chernoff coefficient is `Q = inf_{s∈(0,1)} Q_s`. -/
theorem eq_91 :
    ((∀ u : Fin 2 → ℝ, ∃ D : BOp, IsDisplacementOp D u) ∧
      ∀ r φ : ℝ, ∃ S : BOp, IsSqueezeOp S r φ) ∧
    (∀ (β : ℝ) (ξ : Fin 2 → ℝ) (r φ s : ℝ), 0 < β → 0 < s →
      opPow (gaussState β ξ r φ) s = (Nfac β s : ℂ) • gaussState (s * β) ξ r φ) ∧
    (∀ (β₀ β₁ : ℝ) (ξ₀ ξ₁ : Fin 2 → ℝ) (r₀ r₁ φ₀ φ₁ : ℝ), 0 < β₀ → 0 < β₁ →
      let ρ₀ := gaussState β₀ ξ₀ r₀ φ₀
      let ρ₁ := gaussState β₁ ξ₁ r₁ φ₁
      let Qform : ℝ → ℝ := fun s =>
        2 * Nfac β₀ s * Nfac β₁ (1 - s) *
          (gammaB (s * β₀) • Amat r₀ φ₀ + gammaB ((1 - s) * β₁) • Amat r₁ φ₁).det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-quadInv (gammaB (s * β₀) • Amat r₀ φ₀ + gammaB ((1 - s) * β₁) • Amat r₁ φ₁)
            (ξ₀ - ξ₁))
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, opTrace (opPow ρ₀ s * opPow ρ₁ (1 - s)) = (Qform s : ℂ)) ∧
        QchernOp ρ₀ ρ₁ = ⨅ s : Set.Ioo (0 : ℝ) 1, Qform s) := by sorry

end QChernoffMetric
