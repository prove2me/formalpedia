-- Prove2me | Theorems.hex_6e.hex_1a.Thm_QChernoffMetric_equal_purity_minimizer
-- name    : QChernoffMetric.equal_purity_minimizer
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:30.620381+00:00
-- url     : https://prove2.me/theorems/6e1ad917-debf-5dd8-bc39-838ddcf6e061
-- title:
--   Sec. VI equal-purity minimizer and footnote 5 — $s^*=1/2$ for $r_0=r_1$; $D_{ij}=|U_{ij}|^2$ symmetric for qubits
-- statement:
--   (i) For qubit states of equal purity ($r_0=r_1\le1$) the minimum of $s\mapsto Q_s$ over $[0,1]$ is at $s^*=1/2$. (ii) (Footnote 5) For qubits the doubly stochastic matrix $D_{ij}=|\langle i|U|j\rangle|^2$ is symmetric. (iii) For isospectral qubit states, $Q_s(\rho,U\rho U^\dagger)=\sum_{ij}\lambda_i^s\lambda_j^{1-s}D_{ij}$.
--
--   Differences from the source:
--   - reading: Q_s(ρ, UρU†) = Σᵢⱼ λᵢ^sλⱼ^{1−s}Dᵢⱼ = Σᵢⱼ (λᵢ^sλⱼ^{1−s} + λⱼ^sλᵢ^{1−s})Dᵢⱼ (footnote 5) → only the first equality is stated; the minimizer claim is clause (i); reason: the second expression lacks a factor 1/2 (notation slip); it does not affect the minimizer
--   - encoding: isospectral states ρ = Σ λᵢ|i⟩⟨i| and UρU†, Dᵢⱼ = |⟨i|U|j⟩|² → ρ = V diag(λ) V†, σ = W diag(λ) W†, Dᵢⱼ = |(V†W)ᵢⱼ|²; reason: with U = WV† this is ⟨i|U|j⟩ in the eigenbasis of ρ; same pairs of states
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Sec. VI equal-purity minimizer (pp. 11-12), p. 11

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
import Definitions.hex_4e.hex_c6.Def_QChernoffMetric_Qubit

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Sec. VI equal-purity minimizer and footnote 5** (arXiv:0708.2343v2, pp. 11-12).
(i) For qubit states of equal purity, `‖r₀‖ = ‖r₁‖ ≤ 1`, the function `s ↦ Q_s = tr ρ₀^sρ₁^{1−s}`
attains its minimum over `[0, 1]` at `s* = 1/2`.
(ii) For every `2 × 2` unitary `U` the doubly stochastic matrix `D_ij = |U_ij|²` is symmetric.
(iii) For isospectral qubit states `ρ = V diag(λ) V†`, `σ = W diag(λ) W†` (`λᵢ ≥ 0`, `V, W`
unitary), `Q_s(ρ, σ) = Σᵢⱼ λᵢ^s λⱼ^{1−s} D_ij` with `D_ij = |(V†W)ᵢⱼ|²`, for `s ∈ [0, 1]`. -/
theorem equal_purity_minimizer :
    (∀ r₀ r₁ : Vec3, nrm3 r₀ = nrm3 r₁ → nrm3 r₀ ≤ 1 →
      IsMinOn (Qs (blochState r₀) (blochState r₁)) (Set.Icc 0 1) (1 / 2)) ∧
    (∀ U : Mat 2, U ∈ unitaryGroup (Fin 2) ℂ → ∀ i j, ‖U i j‖ ^ 2 = ‖U j i‖ ^ 2) ∧
    (∀ (lam : Fin 2 → ℝ) (V W : Mat 2), (∀ i, 0 ≤ lam i) →
      V ∈ unitaryGroup (Fin 2) ℂ → W ∈ unitaryGroup (Fin 2) ℂ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Qs (V * diagR lam * Vᴴ) (W * diagR lam * Wᴴ) s =
          ∑ i, ∑ j, lam i ^ s * lam j ^ (1 - s) * ‖(Vᴴ * W) i j‖ ^ 2) := by sorry

end QChernoffMetric
