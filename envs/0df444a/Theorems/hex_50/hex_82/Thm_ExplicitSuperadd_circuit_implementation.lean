-- Prove2me | Theorems.hex_50.hex_82.Thm_ExplicitSuperadd_circuit_implementation
-- name    : ExplicitSuperadd.circuit_implementation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:02.150263+00:00
-- url     : https://prove2.me/theorems/508243b9-d6c0-50f4-b83f-f2d459eb8f4f
-- title:
--   Circuit implementation: $U_H$ realizes $\{H^2,I-H^2\}$, the label circuit realizes $\Phi_0$, the feedforward circuit equals $\Phi^{(k)}_{n,H}$, the adders are Clifford
-- statement:
--   Let $n\ge0$ and $k=2^\ell$ with $\ell\ge0$ arbitrary (labels $I$ are $\ell$-bit strings; this includes the paper's $n,k\ge2$), let $U_I\in M_n$ be unitary, $0\le H\le I_n$ and $G=(I_n-H^2)^{1/2}$.
--
--   1. (Measurement, Eq. (5).) $U_H=\begin{pmatrix}H&-G\\G&H\end{pmatrix}$ is unitary on $\mathbb C^n\otimes\mathbb C^2$, and after preparing the ancilla in $|0\rangle$, applying $U_H$ and measuring the ancilla in the computational basis, outcome $0$ leaves the unnormalized system state $H\rho H$ and outcome $1$ leaves $G\rho G$: this implements the POVM $\{H^2,I-H^2\}$.
--   2. (Label register, Eq. (4).) $H^{\otimes\ell}|0\cdots0\rangle=|+\rangle_E=k^{-1/2}\sum_I|I\rangle_E$; preparing $|+\rangle_E$, applying $U_I$ to the system conditional on the label $I$ and discarding the system gives $\Phi_0(\sigma)=\frac1k\sum_{I,J}\operatorname{Tr}(U_I\sigma U_J^\dagger)|I\rangle\langle J|$; and $\Phi_0$ is the complementary channel of the uniform mixed-unitary channel $\rho\mapsto\frac1k\sum_IU_I\rho U_I^\dagger$: for the isometry $V=\sum_Ik^{-1/2}U_I\otimes|I\rangle$, $\operatorname{Tr}_E(V\rho V^\dagger)$ is the mixed-unitary channel and $\operatorname{Tr}_S(V\rho V^\dagger)=\Phi_0(\rho)$.
--   3. (Feedforward, Eq. (3), Fig. 1.) The whole circuit — measurement, then $\Phi_0$ on either outcome, followed by $D^m_E$ with $D^0_E=\mathrm{id}$ and $D^1_E(X)=\operatorname{Tr}(X)I/k$ — computes $\sum_{m\in\{0,1\}}D^m_E(\cdot)=\Phi^{(k)}_{n,H}(\rho)$ of Eq. (24), and $\Phi^{(k)}_{n,H}(\rho)=\Phi_0(H\rho H)+\operatorname{Tr}[(I_n-H^2)\rho]\frac{I_k}{k}$ (Eq. (3)).
--   4. (Clifford.) For every $q\ge1$, $Q=2^q$, the adders $\mathrm{ADD}_{B\to A}$, $\mathrm{ADD}_{A\to B}$ of Eqs. (16)-(17) and every $T_i=\mathrm{ADD}_{B\to A}^i\mathrm{ADD}_{A\to B}\mathrm{ADD}_{B\to A}^{-i}$ (the unitaries $U_I$ of Eq. (18)) are Clifford operators on $\mathbb C^Q\otimes\mathbb C^Q$ relative to the generalized Pauli operators.
--
--   Differences from the source:
--   - encoding: U_H = [[H, −G], [G, H]] on ℂ^n ⊗ ℂ², measured "in the computational basis" → U_H indexed by (system, ancilla) pairs, block (α, β) = ![![H, −G], ![G, H]] α β; outcome m gives the unnormalized system state (I ⊗ ⟨m|)U_H(ρ ⊗ |0⟩⟨0|)U_H†(I ⊗ |m⟩); reason: no block ordering is needed with product indices; the unnormalized state of outcome m determines both the probability (its trace) and the post-measurement state
--   - encoding: k = 2^ℓ labels I = 1, …, k, "each label I corresponds to an ℓ-bit string" → labels are ℓ-bit strings Fin ℓ → Fin 2; U indexed by them; reason: the paper's identification of labels with bit strings
--   - reading: "Φ₀ is the complementary channel of a uniform mixed-unitary channel" → for the Stinespring isometry V = ∑_I k^{−1/2} U_I ⊗ |I⟩: V†V = I, Tr_E(VρV†) = (1/k)∑ U_I ρ U_I†, Tr_S(VρV†) = Φ₀(ρ); reason: the complementary channel is defined through a Stinespring dilation; this is the standard one
--   - reading: "Note that they [the adders] are Clifford operators relative to the generalized Pauli operators [28]"; "uses only deterministic qudit Clifford unitaries" → ADD_{B→A}, ADD_{A→B} and every T_i (i ∈ Fin M, any M) on ℂ^Q ⊗ ℂ^Q, Q = 2^q, q ≥ 1, are unitary and map each X^a Z^b ⊗ X^{a′} Z^{b′} (X|x⟩ = |x+1⟩, Z|x⟩ = e^{2πix/Q}|x⟩) under conjugation to a phase times such an operator; reason: the standard definition of a qudit Clifford operator (ref. [28])
--   - encoding: G = (I_n − H²)^{1/2} → SuperaddPerm.msqrt (1 − H²), the positive square root by spectral calculus; reason: same operator for 0 ≤ H ≤ I_n
--   - generalization: n, k ≥ 2 (standing assumption of the Supplement for the channel (24), p. 1) → no lower bound on n or on ℓ (k = 2^ℓ, ℓ ≥ 0); reason: every clause is an identity that holds for all n and ℓ, and the paper's case n, k ≥ 2 is an instance
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Abstract and Eqs. (3)-(5), Fig. 1, pp. 1-3 (PDF 1-3)

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
import Definitions.hex_29.hex_8d.Def_ExplicitSuperadd_Circuit

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix
open scoped ComplexOrder

/-- Circuit implementation by measurement and feedforward (Abstract; Eqs. (3)-(5), Fig. 1),
arXiv:2609.26743v2, pp. 1-3. Let `n ≥ 0`, `k = 2^ℓ` (labels = `ℓ`-bit strings; any `n`, `ℓ`, so in particular the paper's `n, k ≥ 2`), `U_I ∈ M_n`
unitary, `0 ≤ H ≤ I_n` and `G = (I_n − H²)^{1/2}`.
(i) `U_H = [[H, −G], [G, H]]` (5) is unitary on `ℂ^n ⊗ ℂ²`, and measuring the ancilla of
`U_H (ρ ⊗ |0⟩⟨0|) U_H†` gives outcome `0` with unnormalized state `HρH` and outcome `1` with `GρG`
(the POVM `{H², I − H²}`).
(ii) `H^{⊗ℓ}|0…0⟩ = |+⟩_E = k^{-1/2} ∑_I |I⟩`; the label circuit `σ ↦ Tr_S[cU(|+⟩⟨+| ⊗ σ)cU†]`,
`cU = ∑_I |I⟩⟨I| ⊗ U_I`, equals `Φ₀` (4); and `Φ₀` is the complementary channel of the uniform
mixed-unitary channel `ρ ↦ (1/k) ∑_I U_I ρ U_I†` for its Stinespring isometry
`V = ∑_I k^{-1/2} U_I ⊗ |I⟩`.
(iii) The whole circuit with feedforward, `ρ ↦ ∑_{m ∈ {0,1}} D^m_E(label circuit(outcome-m state))`,
`D^0_E = id`, `D^1_E(X) = Tr(X) I/k`, equals `Φ^{(k)}_{n,H}(ρ)` (24), which equals
`Φ₀(HρH) + Tr((I_n − H²)ρ) I_k/k` (3).
(iv) For every `q ≥ 1`, `Q = 2^q`, the adders `ADD_{B→A}`, `ADD_{A→B}` (16)-(17) and every
`T_i = ADD_{B→A}^i ADD_{A→B} ADD_{B→A}^{−i}` (the `U_I` of (18)) are Clifford operators on
`ℂ^Q ⊗ ℂ^Q` relative to the generalized Pauli operators. -/
theorem circuit_implementation {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : ℕ)
    (U : (Fin ℓ → Fin 2) → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef) :
    (uH H (SuperaddPerm.msqrt (1 - H * H)) ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ ∧
      ∀ ρ : Matrix ι ι ℂ,
        postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) 0 = H * ρ * H ∧
        postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) 1 =
          SuperaddPerm.msqrt (1 - H * H) * ρ * SuperaddPerm.msqrt (1 - H * H)) ∧
    (plusVec ℓ = (fun _ => (((Real.sqrt ((2 : ℝ) ^ ℓ)) : ℝ) : ℂ)⁻¹) ∧
      (∀ σ : Matrix ι ι ℂ, labelCircuit U σ = phi0 U σ) ∧
      (stineV U)ᴴ * stineV U = 1 ∧
      (∀ ρ : Matrix ι ι ℂ, SuperaddPerm.stinespring (stineV U) ρ = mixedUnitary U ρ) ∧
      (∀ ρ : Matrix ι ι ℂ, ptraceSys (stineV U * ρ * (stineV U)ᴴ) = phi0 U ρ)) ∧
    (∀ ρ : Matrix ι ι ℂ,
      ∑ m : Fin 2, depol m (labelCircuit U
          (postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) m)) =
        chanPhi U H ρ ∧
      phi0 U (H * ρ * H) + ((1 - H * H) * ρ).trace •
          (((Fintype.card (Fin ℓ → Fin 2) : ℂ))⁻¹ • (1 : Matrix (Fin ℓ → Fin 2) (Fin ℓ → Fin 2) ℂ)) =
        chanPhi U H ρ) ∧
    (∀ q : ℕ, 1 ≤ q →
      IsClifford2 (2 ^ q) (addBA (2 ^ q)) ∧ IsClifford2 (2 ^ q) (addAB (2 ^ q)) ∧
      ∀ (M : ℕ) (i : Fin M), IsClifford2 (2 ^ q) (Tadd (2 ^ q) M i)) := by sorry

end ExplicitSuperadd
