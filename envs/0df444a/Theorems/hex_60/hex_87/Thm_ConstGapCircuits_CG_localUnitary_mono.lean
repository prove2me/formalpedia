-- Prove2me | Theorems.hex_60.hex_87.Thm_ConstGapCircuits_CG_localUnitary_mono
-- name    : ConstGapCircuits.CG.localUnitary_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:34.314126+00:00
-- url     : https://prove2.me/theorems/608729be-beda-5c2f-a660-16e4e18828e1
-- title:
--   Monotonicity of local unitary groups
-- statement:
--   If $S\subseteq T$ are sets of qubits, then $\mathrm{LU}(S)\le\mathrm{LU}(T)$: a unitary acting only on the qubits in $S$ also acts only on the qubits in $T$.
--
--   This is used in the source when the one-qubit group $\mathrm{LU}(\{1\})$ is absorbed into the two-qubit group $\mathrm{LU}(\{1,2\})$ in the proof of Theorem 4.1.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 4.1 (absorption of the LU(1) gate projector)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.localUnitary_mono {n : ℕ} (S T : Finset (Fin n)) (hST : S ⊆ T) :
    ∀ a ∈ localUnitary S, a ∈ localUnitary T := by sorry

end ConstGapCircuits
