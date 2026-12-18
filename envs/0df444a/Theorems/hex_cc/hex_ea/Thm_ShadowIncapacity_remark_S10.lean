-- Prove2me | Theorems.hex_cc.hex_ea.Thm_ShadowIncapacity_remark_S10
-- name    : ShadowIncapacity.remark_S10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:35.708422+00:00
-- url     : https://prove2.me/theorems/ccea87bf-cda4-5fc6-aec6-01f9a2e62eec
-- title:
--   Remark S10 — unbiased reconstruction alone is insufficient (amplitude damping)
-- statement:
--   For $0<\gamma<1/2$ and the amplitude-damping channel $A_\gamma$ of (S59): the standard isometry $V|0\rangle=|00\rangle$, $V|1\rangle=\sqrt{1-\gamma}|10\rangle+\sqrt\gamma|01\rangle$ gives $A_\gamma=\operatorname{Tr}_EV\cdot V^\dagger$ and the complement $A^c_\gamma=A_{1-\gamma}$, which is invertible as a linear map. $J^\dagger:=A_\gamma\circ(A^c_\gamma)^{-1}$ defines a complex-linear, adjoint-preserving $J$ with $J^\dagger\circ A^c_\gamma=A_\gamma$, and $J$ reconstructs every observable expectation, also under reference extensions: $\operatorname{Tr}[(A_\gamma)_R(\rho)Y]=\operatorname{Tr}[(A^c_\gamma)_R(\rho)J_R(Y)]$. Moreover $I_c(1_2/2,A_\gamma)=h_2((1-\gamma)/2)-h_2(\gamma/2)>0$ (S60), $Q(A_\gamma)>0$, and $J$ does not satisfy the complete variance comparison (S27).
--
--   Differences from the source:
--   - encoding: (A^c_γ)^{-1}, the inverse of A_{1−γ} as a linear map → an explicit formula ampDampCompInv γ, with the claims that it is a left and a right inverse of A_{1−γ}; reason: the two inverse claims are the paper's invertibility claim and identify the formula with the inverse
--   - encoding: J the map whose Hilbert–Schmidt adjoint is J† = A_γ ∘ (A^c_γ)^{-1} → J := hsAdj (A_γ ∘ ampDampCompInv γ); reason: for linear maps (J†)† = J; the statement then asserts J† ∘ A^c_γ = A_γ as (hsAdj J)(A_{1−γ} X) = A_γ X
--   - encoding: 'reconstructs every observable expectation, also under reference extensions' → Tr[(A_γ)_R(ρ) Y] = Tr[(A^c_γ)_R(ρ) J_R(Y)] for every reference Fin r, state ρ and Hermitian Y; reason: the expectation of Y on Bob's output equals that of J_R(Y) on the environment output
--   - encoding: 'the reconstruction cannot satisfy the complete variance comparison' → the negation of (S27) for this J; reason: the other conditions of Definition S3 are asserted to hold, so this is exactly the failure of the variance comparison
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
-- source:
--   arXiv:2607.24693v3, Remark S10 (Unbiased reconstruction alone is insufficient), p. S13, PDF 22

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Remark S10** (Unbiased reconstruction alone is insufficient; arXiv:2607.24693v3, p. S13).
For `0 < γ < 1/2` and the amplitude-damping channel `A_γ` (S59):
the standard isometry `V|0⟩ = |00⟩`, `V|1⟩ = √(1−γ)|10⟩ + √γ|01⟩` gives `A_γ = Tr_E V·V†` and the
complement `A^c_γ = A_{1−γ}`, which is invertible as a linear map; `J† := A_γ ∘ (A^c_γ)^{-1}`
defines a complex-linear, adjoint-preserving `J` with `J† ∘ A^c_γ = A_γ`, which reconstructs every
observable expectation under every reference extension; `I_c(1₂/2, A_γ) = h₂((1−γ)/2) − h₂(γ/2) > 0`
(S60); `Q(A_γ) > 0`; and `J` does not satisfy the complete variance comparison (S27). -/
theorem remark_S10 (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (ampDampIso γ)ᴴ * ampDampIso γ = 1 ∧
    (∀ X : Op (Fin 2), stinespringMap (ampDampIso γ) X = ampDamp γ X) ∧
    (∀ X : Op (Fin 2), stinespringComp (ampDampIso γ) X = ampDamp (1 - γ) X) ∧
    Function.LeftInverse (ampDampCompInv γ) (ampDamp (1 - γ)) ∧
    Function.RightInverse (ampDampCompInv γ) (ampDamp (1 - γ)) ∧
    IsCLinear (ampDampJ γ) ∧ IsAdjPres (ampDampJ γ) ∧
    (∀ X : Op (Fin 2), hsAdj (ampDampJ γ) (ampDamp (1 - γ) X) = ampDamp γ X) ∧
    (∀ (r : ℕ) (ρ : Op (Fin r × Fin 2)) (Y : Op (Fin r × Fin 2)), IsDensity ρ → Y.IsHermitian →
      (ampR (ampDamp γ) ρ * Y).trace =
        (ampR (ampDamp (1 - γ)) ρ * ampR (ampDampJ γ) Y).trace) ∧
    cohInfo ((1 / 2 : ℂ) • (1 : Op (Fin 2))) (ampDamp γ) =
      WildeQIT.binaryEntropy ((1 - γ) / 2) - WildeQIT.binaryEntropy (γ / 2) ∧
    0 < WildeQIT.binaryEntropy ((1 - γ) / 2) - WildeQIT.binaryEntropy (γ / 2) ∧
    0 < Qcap (ampDamp γ) ∧
    ¬ (∀ (r : ℕ) (ρ : Op (Fin r × Fin 2)) (Y : Op (Fin r × Fin 2)), IsDensity ρ → Y.IsHermitian →
      variance (ampR (ampDamp (1 - γ)) ρ) (ampR (ampDampJ γ) Y) ≤
        variance (ampR (ampDamp γ) ρ) Y) := by sorry

end ShadowIncapacity
