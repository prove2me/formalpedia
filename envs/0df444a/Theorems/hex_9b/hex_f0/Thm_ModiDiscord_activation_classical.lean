-- Prove2me | Theorems.hex_9b.hex_f0.Thm_ModiDiscord_activation_classical
-- name    : ModiDiscord.activation_classical
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:57.149538+00:00
-- url     : https://prove2.me/theorems/9bf038e0-6dfe-5ce8-a7ea-d79d2711d372
-- title:
--   Sec. V.B.3 — the activated state $\tilde\rho_{A:A'}$ is classical (equivalently separable) iff $U\rho_AU^\dagger$ is diagonal; some local unitaries make it so iff $\rho_A$ is fully classical
-- statement:
--   Let $\rho_A$ be an $n$-qubit state, $U=U_1\otimes\cdots\otimes U_n$ local unitaries and $\tilde\rho_{A:A'}=\mathrm{CNOT}^{\otimes n}((U\rho_AU^\dagger)\otimes|0\dots0\rangle\langle0\dots0|)\mathrm{CNOT}^{\otimes n\dagger}$. For every $U$, $\tilde\rho_{A:A'}$ is classical-classical in the cut $A:A'$ iff it is separable in that cut iff $U\rho_AU^\dagger$ is diagonal in the computational basis. Hence some local unitaries make $\tilde\rho_{A:A'}$ classical (equivalently unentangled) iff $\rho_A$ is fully classical (Eq. (87)).
--
--   Differences from the source:
--   - reading: 'σ_AB is classical if and only if ρ_A is fully classical' and 'q_zz′ = q_zz′ δ_zz′' → ρ̃_{A:A'} (activated ρ U) and q_{zz'} = q_{zz} δ_{zz'}; reason: the page's last line names the activated state σ_AB and garbles the diagonal condition; the paragraph is about ρ̃_{A:A'}
--   - reading: 'ρ̃_{A:A'} is classical … iff ρ_A is fully classical' → for each U: CC ⟺ separable ⟺ UρU† diagonal; and ∃ U with ρ̃ CC (resp. separable) ⟺ ρ fully classical; reason: the activated state depends on the chosen local unitaries; the page's claim is for a suitable choice
--   - encoding: an n-qubit state ρ_A → n : ℕ arbitrary, register Fin n → Fin 2; reason: n = 0 (the one-point system) is included and the statement holds there; every n ≥ 1 is the source's case
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. V.B.3 (activation: classical iff fully classical), p. 32

import Definitions.hex_68.hex_7b.Def_ModiDiscord_Distillation

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Entanglement activation: classical iff fully classical** (Modi et al., arXiv:1112.6238v3,
Sec. V.B.3, p. 32). Let `ρ_A` be an `n`-qubit state, `U = U_1 ⊗ ⋯ ⊗ U_n` local unitaries, and
`ρ̃_{A:A'} = CNOT^{⊗n}((U ρ_A U†) ⊗ |0…0⟩⟨0…0|) CNOT^{⊗n}†` (CNOT from qubit `i` of `A` to qubit `i`
of `A'`). For each `U`: `ρ̃_{A:A'}` is classical-classical in the cut `A : A'` iff it is separable in
that cut iff `U ρ_A U†` is diagonal in the computational basis. Hence some local unitaries make
`ρ̃` classical (equivalently unentangled) iff `ρ_A` is fully classical (Eq. (87)). -/
theorem activation_classical (n : ℕ) (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∀ U : Fin n → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        (NoLocalBroadcast.Broadcast.IsClassicalClassical (activated ρ U) ↔
          (localUnitaryProd U * ρ * (localUnitaryProd U)ᴴ).IsDiag) ∧
        (MadhokDiscord.IsSeparable (activated ρ U) ↔
          (localUnitaryProd U * ρ * (localUnitaryProd U)ᴴ).IsDiag)) ∧
    ((∃ U : Fin n → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        NoLocalBroadcast.Broadcast.IsClassicalClassical (activated ρ U)) ↔
      IsFullyClassical (X := fun _ : Fin n => Fin 2) ρ) ∧
    ((∃ U : Fin n → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        MadhokDiscord.IsSeparable (activated ρ U)) ↔
      IsFullyClassical (X := fun _ : Fin n => Fin 2) ρ) := by sorry

end ModiDiscord
