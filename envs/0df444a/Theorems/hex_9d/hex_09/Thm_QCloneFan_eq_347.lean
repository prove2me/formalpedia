-- Prove2me | Theorems.hex_9d.hex_09.Thm_QCloneFan_eq_347
-- name    : QCloneFan.eq_347
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:53.799778+00:00
-- url     : https://prove2.me/theorems/9d096fe1-02f7-545a-bfe1-6f882d66a47a
-- title:
--   Eqs. (343)-(347) — sequential N → M cloning: QFT on the ancilla and the phase gate give e^{i(M−N)θ}|Ψ_M⟩
-- statement:
--   For `N ≥ 1`, `M = N + K`, amplitudes `x₀, x₁` and `m′ ∈ {0, …, N}`: with `|Ψ^{(m)}_M⟩ = Σ_{j=0}^{M−N} β_{mj}|(M−m−j)0, (m+j)1⟩ ⊗ |(M−N−j)1, j0⟩_R` (336), `β_{mj} = √(C(M−m−j, M−N−j) C(m+j, j)/C(M+1, N+1))`, `|Ψ_M⟩ = Σ_m x₀^{N−m}x₁^m√C(N,m)|Ψ^{(m)}_M⟩` (337) and `|Ψ′_M⟩ = Σ_m e^{2πimm′/(N+1)} x₀^{N−m}x₁^m√C(N,m)|Ψ^{(m)}_M⟩` (345): (343)-(344) the generalized Hadamard on the ancilla label turns `Σ_m |m⟩ ⊗ x₀^{N−m}x₁^m√C(N,m)|Ψ^{(m)}_M⟩` into `(N+1)^{-1/2}Σ_{m′}|m′⟩ ⊗ |Ψ′_M⟩`, and when `|x₀|² + |x₁|² = 1` every `|Ψ′_M⟩` is a unit vector (each outcome `m′` has probability `1/(N+1)`); (346)-(347) the phase gate `U_S = |0⟩⟨0| + e^{iθ}|1⟩⟨1|`, `θ = −2πm′/(N+1)`, on all `2M − N` qubits gives `U_S^{⊗(2M−N)}|Ψ′_M⟩ = e^{i(M−N)θ}|Ψ_M⟩`.
--
--   Differences from the source:
--   - encoding: ancilla basis |0⟩^{⊗N−m}|1⟩^{⊗m} ⊗ |φ_F^{(m)}⟩ → an orthonormal label |m⟩, m ∈ {0, …, N}; reason: the generalized Hadamard (343) acts on these orthonormal states
--   - encoding: R_j = |(M−N−j)1, j0⟩_R → dicke (M−N) (M−N−j) on the M − N machine qubits; reason: the Dicke state with M−N−j ones
--   - encoding: M ≥ N → M = N + K; reason: no natural-number subtraction
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. IX.B, Eqs. (343)-(347), p. 77

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. IX.B, Eqs. (335)-(347)** (arXiv:1301.2956v4, pp. 74-77; Dang and Fan, sequential `N → M`
UQCM). For `N ≥ 1`, `M = N + K`, amplitudes `x₀, x₁` and `m′ ∈ {0, …, N}`: with
`|Ψ^{(m)}_M⟩ = Σ_{j=0}^{M−N} β_{mj}|(M−m−j)0, (m+j)1⟩ ⊗ |(M−N−j)1, j0⟩_R` (336),
`β_{mj} = √(C(M−m−j, M−N−j) C(m+j, j)/C(M+1, N+1))`, `|Ψ_M⟩ = Σ_m x₀^{N−m}x₁^m√C(N,m)|Ψ^{(m)}_M⟩`
(337) and `|Ψ′_M⟩ = Σ_m e^{2πimm′/(N+1)} x₀^{N−m}x₁^m√C(N,m)|Ψ^{(m)}_M⟩` (345): (343)-(344) the
generalized Hadamard on the ancilla label turns `Σ_m |m⟩ ⊗ x₀^{N−m}x₁^m√C(N,m)|Ψ^{(m)}_M⟩` into
`(N+1)^{-1/2}Σ_{m′}|m′⟩ ⊗ |Ψ′_M⟩`, and when `|x₀|² + |x₁|² = 1` every `|Ψ′_M⟩` is a unit vector (each
outcome `m′` has probability `1/(N+1)`); (346)-(347) the phase gate
`U_S = |0⟩⟨0| + e^{iθ}|1⟩⟨1|`, `θ = −2πm′/(N+1)`, on all `2M − N` qubits gives
`U_S^{⊗(2M−N)}|Ψ′_M⟩ = e^{i(M−N)θ}|Ψ_M⟩`. -/
theorem eq_347 (N K : ℕ) (hN : 1 ≤ N) (x₀ x₁ : ℂ) (m' : Fin (N + 1)) :
    let M := N + K
    let β : Fin (N + 1) → Fin (K + 1) → ℝ := fun m j =>
      Real.sqrt (((Nat.choose ((N - m) + (K - j)) (K - j) * Nat.choose (m + j) j : ℕ) : ℝ) /
        (Nat.choose (M + 1) (N + 1) : ℝ))
    let Ψm : Fin (N + 1) → (Fin M → Fin 2) × (Fin K → Fin 2) → ℂ := fun m p =>
      ∑ j : Fin (K + 1), (β m j : ℂ) * dicke M (m + j) p.1 * dicke K (K - j) p.2
    let coef : Fin (N + 1) → ℂ := fun m =>
      x₀ ^ (N - (m : ℕ)) * x₁ ^ (m : ℕ) * (Real.sqrt (Nat.choose N m) : ℂ)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N + 1))
    let ΨM : (Fin M → Fin 2) × (Fin K → Fin 2) → ℂ := fun p => ∑ m : Fin (N + 1), coef m * Ψm m p
    let Ψ' : Fin (N + 1) → (Fin M → Fin 2) × (Fin K → Fin 2) → ℂ := fun m'' p =>
      ∑ m : Fin (N + 1), ω ^ ((m : ℕ) * (m'' : ℕ)) * coef m * Ψm m p
    let θ : ℝ := -(2 * Real.pi * (m' : ℕ) / (N + 1))
    let US : (Fin M → Fin 2) × (Fin K → Fin 2) → ℂ := fun p =>
      Complex.exp (Complex.I * θ * ((ones p.1 + ones p.2 : ℕ) : ℂ))
    ((fun q : Fin (N + 1) × ((Fin M → Fin 2) × (Fin K → Fin 2)) =>
        ∑ m : Fin (N + 1), ((Real.sqrt (N + 1))⁻¹ : ℂ) * ω ^ ((m : ℕ) * (q.1 : ℕ)) * (coef m * Ψm m q.2)) =
      fun q => ((Real.sqrt (N + 1))⁻¹ : ℂ) * Ψ' q.1 q.2) ∧
    (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 = 1 → IsUnitVec (Ψ' m')) ∧
    (fun p => US p * Ψ' m' p) = fun p => Complex.exp (Complex.I * ((K : ℝ) * θ)) * ΨM p := by sorry

end QCloneFan
