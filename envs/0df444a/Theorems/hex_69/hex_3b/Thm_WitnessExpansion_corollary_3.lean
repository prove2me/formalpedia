-- Prove2me | Theorems.hex_69.hex_3b.Thm_WitnessExpansion_corollary_3
-- name    : WitnessExpansion.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:34.890909+00:00
-- url     : https://prove2.me/theorems/693b437b-f9aa-568e-9308-04916fcf0063
-- title:
--   Corollary 3 — WE 4-criterion with a rank-1 magic projector for qubit magic
-- statement:
--   Let $n\ge1$ and $d=2^n$. There is a pure state $\Phi$ with $P_2(\Phi)<4/(d+3)$. For every pure seed $\Phi=|\Phi\rangle\langle\Phi|$ and every state $\rho$: $\|\rho\|^4_{\Phi,\mathrm{Cl}_n,4}=\frac{6P_2(\Phi)}{d(d+1)(d+2)}\hat q_{[4]}(\rho)+\frac{24(d-P_2(\Phi))}{d(d-1)(d+1)(d+2)(d+4)}(\hat p_{[4]}(\rho)-\hat q_{[4]}(\rho))$ (67); $C^4_{\Phi,\mathrm{Cl}_n,4}=\frac{6(P_2(\Phi)+4)}{d(d+1)(d+2)(d+4)}$ (68); for every pure $\psi$, $\|\psi\|^4_{\Phi,\mathrm{Cl}_n,4}-C^4_{\Phi,\mathrm{Cl}_n,4}=\frac{6[4-P_2(\Phi)(d+3)]}{d(d-1)(d+1)(d+2)(d+4)}(1-P_2(\psi))$ (69); and if $P_2(\Phi)<4/(d+3)$, then for every pure $\psi$, $\|\psi\|_{\Phi,\mathrm{Cl}_n,4}>C_{\Phi,\mathrm{Cl}_n,4}\iff\psi\notin\Sigma_n$ (70).
--
--   Differences from the source:
--   - generalization: (67)-(69) for the rank-1 projector Φ with P_2(Φ) < 4/(d+3) → (67)-(69) for every pure Φ; reason: the paper's proof of (67)-(69) (Appendix E 3) uses only that Φ is a rank-1 projector; the source's Φ is a special case; (70) keeps the hypothesis P_2(Φ) < 4/(d+3)
--   - encoding: n-qubit Hilbert space, d = 2^n → basis Fin n → Fin 2 (published FermiCap.Gaussian.Qubits), qubit 0 the first factor; reason: relabelling of the computational basis
--   - encoding: Haar measure of Cl_n (normalizer of the Pauli group in U(d), containing all global phases) → haarProb (clifford n); reason: the normalizer of a finite set is closed; global phases do not change Tr(U†OUρ)
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
--   - encoding: (C^d)^{⊗4}, P^{(4)}_π, p_λ, q_λ, p̂_λ, q̂_λ, χ_λ, d_λ, D^±_λ → Fin 4 → Qubits n, permOp, pMom, qMom, pHat, qHat (character sums (E16)), chi (Table II), spechtDim, dPlus, dMinus (Table I); reason: the paper's definitions; π is any permutation of cycle type λ
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
-- source:
--   arXiv:2606.27105v1, Corollary 3, p. 11

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Corollary 3** (WE 4-criterion with rank-1 projector for qubit magic), arXiv:2606.27105v1,
p. 11. Let `n ≥ 1`, `d = 2^n`. There is a pure state `Φ` with `P_2(Φ) < 4/(d+3)`. For every pure
seed `Φ = |Φ⟩⟨Φ|` and every state `ρ`,
`‖ρ‖⁴_{Φ,Cl_n,4} = 6P_2(Φ)/(d(d+1)(d+2)) q̂_[4](ρ) + 24(d−P_2(Φ))/(d(d−1)(d+1)(d+2)(d+4))
(p̂_[4](ρ) − q̂_[4](ρ))` (67); the stabilizer threshold is
`C⁴_{Φ,Cl_n,4} = 6(P_2(Φ)+4)/(d(d+1)(d+2)(d+4))` (68); for every pure `ψ`,
`‖ψ‖⁴ − C⁴ = 6[4 − P_2(Φ)(d+3)](1 − P_2(ψ))/(d(d−1)(d+1)(d+2)(d+4))` (69); and if
`P_2(Φ) < 4/(d+3)`, then for every pure `ψ`, `‖ψ‖_{Φ,Cl_n,4} > C_{Φ,Cl_n,4} ⇔ ψ ∉ Σ_n` (70). -/
theorem corollary_3 (n : ℕ) (hn : 1 ≤ n) :
    let d : ℝ := (2 : ℝ) ^ n
    (∃ Φ : Qubits n → ℂ, IsUnitVec Φ ∧ pauliFourth Φ < 4 / (d + 3)) ∧
    (∀ Φ : Qubits n → ℂ, IsUnitVec Φ →
      (∀ ρ : Op n, IsState ρ →
        ((weMoment (proj Φ) (clifford n) 4 ρ : ℝ) : ℂ) =
          ((6 * pauliFourth Φ / (d * (d + 1) * (d + 2)) : ℝ) : ℂ) * qHat p4 ρ +
            ((24 * (d - pauliFourth Φ) / (d * (d - 1) * (d + 1) * (d + 2) * (d + 4)) : ℝ) : ℂ) *
              (pHat p4 ρ - qHat p4 ρ)) ∧
      weThreshold (proj Φ) (clifford n) 4 (stab n) ^ 4 =
        6 * (pauliFourth Φ + 4) / (d * (d + 1) * (d + 2) * (d + 4)) ∧
      (∀ ψ : Qubits n → ℂ, IsUnitVec ψ →
        weMoment (proj Φ) (clifford n) 4 (proj ψ) - weThreshold (proj Φ) (clifford n) 4 (stab n) ^ 4 =
          6 * (4 - pauliFourth Φ * (d + 3)) / (d * (d - 1) * (d + 1) * (d + 2) * (d + 4)) *
            (1 - pauliFourth ψ))) ∧
    (∀ Φ : Qubits n → ℂ, IsUnitVec Φ → pauliFourth Φ < 4 / (d + 3) →
      ∀ ψ : Qubits n → ℂ, IsUnitVec ψ →
        (weThreshold (proj Φ) (clifford n) 4 (stab n) < weNorm (proj Φ) (clifford n) 4 (proj ψ) ↔
          proj ψ ∉ stabPure n)) := by sorry

end WitnessExpansion
