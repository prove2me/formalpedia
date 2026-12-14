-- Prove2me | Theorems.hex_bd.hex_d1.Thm_DCPSim_proposition_9
-- name    : DCPSim.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:47.183014+00:00
-- url     : https://prove2.me/theorems/bdd1d8ee-b0fa-5a58-86e2-ad1f019a84e3
-- title:
--   Proposition 9 — $D(U\psi)=\langle Ug_iU^\dagger\rangle$ for Pauli, CNOT, $T$ and $T^\dagger$ gates
-- statement:
--   Let $\psi$ be a state with $D(\psi)=\langle g_1,\dots,g_m\rangle$ and let $U$ be a Pauli operator ($i^cX(a)Z(b)$), a CNOT gate $\mathrm{CNOT}_{c\to t}$ ($c\ne t$), or a $T_j$ or $T_j^\dagger$ gate. Then $Ug_1U^\dagger,\dots,Ug_mU^\dagger$ are DCP operators and $D(U\psi)=\langle Ug_1U^\dagger,\dots,Ug_mU^\dagger\rangle$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 9, p. 14

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 9, p. 14 (updating under Pauli, CNOT and `T` gates). Let `ψ`
be a state with `D(ψ) = ⟨g₁, …, g_m⟩`, and let `U` be a Pauli operator, a CNOT gate, or a `T` or
`T^†` gate. Then `Ug₁U^†, …, Ug_mU^†` are DCP operators and `D(Uψ) = ⟨Ug₁U^†, …, Ug_mU^†⟩`. -/
theorem proposition_9 {n : ℕ} (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) {m : ℕ}
    (g : Fin m → (Mat n)ˣ) (hD : Dstab ψ = Subgroup.closure (Set.range g)) (U : (Mat n)ˣ)
    (hU : (U : Mat n) ∈ PauliSet n ∨ (∃ c t, c ≠ t ∧ (U : Mat n) = CNOT c t) ∨
      (∃ j, (U : Mat n) = Tq j) ∨ (∃ j, (U : Mat n) = Tdg j)) :
    (∀ i, U * g i * U⁻¹ ∈ DCPGroup n) ∧
      Dstab ((U : Mat n).mulVec ψ) = Subgroup.closure (Set.range fun i => U * g i * U⁻¹) := by sorry

end DCPSim
