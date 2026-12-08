-- Prove2me | Theorems.hex_82.hex_a0.Thm_WitnessExpansion_corollary_8
-- name    : WitnessExpansion.corollary_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:34.205382+00:00
-- url     : https://prove2.me/theorems/82a0d9f9-f80d-5719-8b86-1379f165b09a
-- title:
--   Corollary 8 — pure-state reduction and stabilizer threshold for $\tilde T$
-- statement:
--   For $n\ge1$, $d=2^n$ and a pure state $\psi$ with $P_2(\psi)=\frac1d\sum_P|\langle\psi|P|\psi\rangle|^4$ (E114): $\|\psi\|^4_{\tilde T,\mathrm{Cl}_n,4}=\frac{a_{[4]}}{D^+_{[4]}}\frac{P_2(\psi)}d+\frac{b_{[4]}}{D^-_{[4]}}(1-\frac{P_2(\psi)}d)=\frac{24(7-4\sqrt3)(d-8)}{d(d-1)(d+1)(d+2)(d+4)}P_2(\psi)+C_4$ (E115) with $C_4$ of (E116); every pure stabilizer state $\varphi$ has $P_2(\varphi)=1$; and with $\Delta_4=d(d+1)(d+2)(d+4)$, $C^4_{\tilde T,\mathrm{Cl}_n,4}=\frac{a_{[4]}}{dD^+_{[4]}}+\frac{(1-1/d)b_{[4]}}{D^-_{[4]}}=\Delta_4^{-1}[d^4+(11-4\sqrt3)d^3+(114-64\sqrt3)d^2+(976-560\sqrt3)d+4544-2624\sqrt3]$ (E118).
--
--   Differences from the source:
--   - encoding: n-qubit triangle witness T = (I+X−Y+Z)/(1+√3) ⊗ |0^{n−1}⟩⟨0^{n−1}| (62) → n ≥ 1 (triangleOp n on qubit 0 and the last n−1 qubits); reason: T is only defined for n ≥ 1
--   - encoding: n-qubit Hilbert space, d = 2^n → basis Fin n → Fin 2 (published FermiCap.Gaussian.Qubits), qubit 0 the first factor; reason: relabelling of the computational basis
--   - encoding: Haar measure of Cl_n (normalizer of the Pauli group in U(d), containing all global phases) → haarProb (clifford n); reason: the normalizer of a finite set is closed; global phases do not change Tr(U†OUρ)
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
--   - encoding: (C^d)^{⊗4}, P^{(4)}_π, p_λ, q_λ, p̂_λ, q̂_λ, χ_λ, d_λ, D^±_λ → Fin 4 → Qubits n, permOp, pMom, qMom, pHat, qHat (character sums (E16)), chi (Table II), spechtDim, dPlus, dMinus (Table I); reason: the paper's definitions; π is any permutation of cycle type λ
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
--   - encoding: pure state ψ = |ψ⟩⟨ψ| → proj ψ for a unit vector ψ; reason: same objects
-- source:
--   arXiv:2606.27105v1, Corollary 8, p. 48

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Corollary 8** (pure-state reduction and the stabilizer threshold), arXiv:2606.27105v1, p. 48.
For `n ≥ 1`, `d = 2^n`, and a pure state `ψ` with Pauli fourth moment
`P_2(ψ) = d⁻¹Σ_P|⟨ψ|P|ψ⟩|⁴` (E114):
`‖ψ‖⁴_{T̃,Cl_n,4} = (a_[4]/D^+_[4])P_2(ψ)/d + (b_[4]/D^-_[4])(1 − P_2(ψ)/d)
= 24(7−4√3)(d−8)/(d(d−1)(d+1)(d+2)(d+4)) P_2(ψ) + C_4` (E115) with the constant `C_4` of (E116),
where `a_[4] = q̂_[4](T̃)`, `b_[4] = p̂_[4](T̃) − q̂_[4](T̃)`; every pure stabilizer state `φ` has
`P_2(φ) = 1`; and with `Δ_4 = d(d+1)(d+2)(d+4)` (E117),
`C⁴_{T̃,Cl_n,4} = a_[4]/(dD^+_[4]) + (1−1/d)b_[4]/D^-_[4] = Δ_4⁻¹[d⁴ + (11−4√3)d³ + (114−64√3)d²
+ (976−560√3)d + 4544 − 2624√3]` (E118). -/
theorem corollary_8 (n : ℕ) (hn : 1 ≤ n) :
    let d : ℂ := (2 : ℂ) ^ n
    let s : ℂ := (Real.sqrt 3 : ℂ)
    let a4 : ℂ := qHat p4 (triangleStd n)
    let b4 : ℂ := pHat p4 (triangleStd n) - qHat p4 (triangleStd n)
    let C4 : ℂ := (-3200 + 1856 * s + 3400 * d - 1968 * s * d + 862 * d ^ 2 - 496 * s * d ^ 2 +
        103 * d ^ 3 - 60 * s * d ^ 3 + 10 * d ^ 4 - 4 * s * d ^ 4 + d ^ 5) /
      (d * (d - 1) * (d + 1) * (d + 2) * (d + 4))
    (∀ ψ : Qubits n → ℂ, IsUnitVec ψ →
      ((weMoment (triangleStd n) (clifford n) 4 (proj ψ) : ℝ) : ℂ) =
          a4 / dPlus d p4 * ((pauliFourth ψ : ℝ) : ℂ) / d +
            b4 / dMinus d p4 * (1 - ((pauliFourth ψ : ℝ) : ℂ) / d) ∧
      ((weMoment (triangleStd n) (clifford n) 4 (proj ψ) : ℝ) : ℂ) =
          24 * (7 - 4 * s) * (d - 8) / (d * (d - 1) * (d + 1) * (d + 2) * (d + 4)) * ((pauliFourth ψ : ℝ) : ℂ) + C4) ∧
    (∀ φ : Qubits n → ℂ, IsUnitVec φ → proj φ ∈ stabPure n → pauliFourth φ = 1) ∧
    (((weThreshold (triangleStd n) (clifford n) 4 (stab n) ^ 4 : ℝ) : ℂ) =
        a4 / (d * dPlus d p4) + (1 - 1 / d) * b4 / dMinus d p4) ∧
    (((weThreshold (triangleStd n) (clifford n) 4 (stab n) ^ 4 : ℝ) : ℂ) =
        (d ^ 4 + (11 - 4 * s) * d ^ 3 + (114 - 64 * s) * d ^ 2 + (976 - 560 * s) * d +
          4544 - 2624 * s) / (d * (d + 1) * (d + 2) * (d + 4))) := by sorry

end WitnessExpansion
