-- Prove2me | Theorems.hex_da.hex_1f.Thm_SharpPauliEntanglement_Exact_anti_le_overlap
-- name    : SharpPauliEntanglement.Exact.anti_le_overlap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:32.998722+00:00
-- url     : https://prove2.me/theorems/da1ffb89-6b3b-4f8c-87e8-60d9b34b2f8d
-- title:
--   Anticommuting Pauli terms overlap
-- statement:
--   Let $H=\sum_{i\in V}J_iP_i$ be a Pauli Hamiltonian on $n$ qubits with nonidentity Pauli words $P_i$. Let $G$ be its term-overlap graph (distinct labels are adjacent when their words act nontrivially on a common qubit) and let $A$ be its anticommutation graph (distinct labels $i,j$ are adjacent when $P_iP_j=-P_jP_i$). Then
--
--   $$A\subseteq G,$$
--
--   i.e. every anticommuting pair of terms has overlapping supports.
--
--   This is the inclusion $E_A\subseteq E$ stated in Section 2 of the source; it is what allows the anticommutation weights $w_A$ to be treated as a red/blue colouring of the overlap graph.
-- source:
--   Bobak T. Kiani, Sharp universal death of entanglement threshold for Pauli Hamiltonians, STOC 2027 submission #159, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/159.pdf, p. 8 (Section 2: the anticommutation graph satisfies E_A ⊆ E)

import Definitions.hex_d6.hex_26.Def_SharpPauliEntanglement_Exact_Polymers

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SharpPauliEntanglement.Exact

/-- Kiani, p. 8: anticommuting Pauli terms overlap, so the anticommutation graph is a
subgraph of the term-overlap graph. -/
theorem anti_le_overlap {n m : ℕ} (H : PauliHamiltonian (Fin n) (Fin m)) :
    antiGraph H ≤ overlapGraph H := by sorry

end SharpPauliEntanglement.Exact
