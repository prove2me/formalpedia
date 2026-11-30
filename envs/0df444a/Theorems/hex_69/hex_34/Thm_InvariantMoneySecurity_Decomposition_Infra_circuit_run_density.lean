-- Prove2me | Theorems.hex_69.hex_34.Thm_InvariantMoneySecurity_Decomposition_Infra_circuit_run_density
-- name    : InvariantMoneySecurity.Decomposition.Infra.circuit_run_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:44:43.771163+00:00
-- url     : https://prove2.me/theorems/69343811-a60a-5ce2-9892-7b6351b5ba0b
-- title:
--   Circuit execution preserves density matrices
-- statement:
--   Let $C$ be a concrete quantum circuit with $i$ input qubits and $o$ retained output qubits: it initializes its ancilla qubits to $|0\rangle$, applies a sequence of unitary local gates (each acting on at most three wires), and traces out every wire that is not a designated output. Write $\Phi_C$ for the resulting map on $2^i\times 2^i$ matrices.
--
--   If $\rho$ is a density matrix, that is,
--   $$\rho\succeq 0\quad\text{and}\quad\operatorname{Tr}\rho=1,$$
--   then $\Phi_C(\rho)$ is again a density matrix: $\Phi_C(\rho)\succeq0$ and $\operatorname{Tr}\Phi_C(\rho)=1$.
--
--   This is the statement that circuit execution is a quantum channel (completely positive and trace preserving on the relevant inputs). It is needed whenever a verifier bound such as Lemma 3.4, which is stated for density matrices, is applied to the output of an algorithm.
--
--   **Formalization Note** The circuit is `Circuit i o` from the mission's uniform-circuit model and $\Phi_C$ is `Circuit.run`; positivity is `Matrix.PosSemidef` with the complex order.
-- source:
--   Schmiedel and Yu, Anchoring the Security of Invariant Quantum Money, STOC 2027 submission #164, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/164.pdf, Section 2 (quantum algorithms as uniform circuits, used throughout Section 6); standard fact

import Definitions.hex_ee.hex_d3.Def_InvariantMoneySecurity_Decomposition_UniformCircuits
set_option autoImplicit false
open scoped ComplexOrder

namespace InvariantMoneySecurity.Decomposition.Infra
open InvariantMoneySecurity.Decomposition

/-- Executing a concrete circuit (clean ancillas, unitary local gates, partial trace) maps
density matrices to density matrices. -/
theorem circuit_run_density {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (C.run ρ).PosSemidef ∧ (C.run ρ).trace = 1 := by sorry

end InvariantMoneySecurity.Decomposition.Infra
