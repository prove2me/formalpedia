-- Prove2me | Theorems.hex_6d.hex_eb.Thm_IntrinsicCutCost_remark_3_6
-- name    : IntrinsicCutCost.remark_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:20.324607+00:00
-- url     : https://prove2.me/theorems/6debf6c4-e972-5f13-94ef-a56e4aeccf74
-- title:
--   Remark 3.6: primitive-dependent crossing counts and the sharp constant
-- statement:
--   Let $C$ be an exact circuit (Definition 2.2) for a stabilizer code with binary space $S$, $L$ a hardware region, $U=Q\cap L$, $b_L=|\partial L|$ and $\nu_L$ the size of a largest matching of boundary edges.
--
--   1. If every crossing operation is a CNOT, every nonzero trajectory has $g_L^{\rm CNOT}(\beta)\ge\chi_U(S)$, and for $b_L>0$ the worst-case number $T_{\rm CNOT}$ of layers containing CNOTs satisfies $T_{\rm CNOT}\ge\chi_U(S)/b_L$.
--   2. The same crossing-count bound holds when every crossing operation is a CNOT, a CZ, or an individual projective two-qubit Pauli measurement.
--   3. If every crossing operation is a unitary or an individual Pauli measurement, every nonzero trajectory satisfies
--   $$
--   \chi_U(S)\le 2g_L^{\rm unitary}(\beta)+g_L^{\rm Pauli\ measurement}(\beta).
--   $$
--   4. $g_L(\beta)\le\operatorname{depth}(C)\,\nu_L$ on every nonzero trajectory, and for $\nu_L>0$, $\operatorname{depth}(C)\ge\chi_U(S)/(2\nu_L)$.
--   5. Sharpness: for two data qubits joined by one hardware edge and $S=\langle XX,ZZ\rangle$, $\chi_U=2$ and $b_L=1$, and an exact circuit of depth one exists (a joint Bell-basis Lüders measurement across the edge), so the factor $1/2$ of Theorem 3.5 cannot be improved.
--
--   The remark refines the goal theorem by the operator Schmidt rank of the crossing primitive; its CNOT clause is part of the paper's main result (Theorem 1.1).
--
--   Differences from the source:
--   - reading: CNOT, CZ, projective two-qubit Pauli measurement as primitives → primitives each of whose Kraus operators is a scalar multiple of the CNOT/CZ matrix, or of (I ± P)/2 for a two-qubit Pauli P; reason: this covers every Kraus refinement of these primitives
--   - reading: g^unitary and g^Pauli measurement in (3.11) → a crossing operation that is both a unitary and a Pauli measurement is counted in the Pauli term; reason: the stronger of the two possible countings; it is the one the operator Schmidt rank argument gives
--   - reading: T_CNOT, the worst-case number of layers containing CNOTs → maximum over nonzero trajectories of the number of layers containing a CNOT; reason: the paper's depth convention for worst-case counts
--   - reading: this depth-one primitive attains χ_U/2 = 1 → existence of an exact depth-one circuit with only two-qubit primitives for S = ⟨XX, ZZ⟩ on one edge, with χ_U = 2 and b_L = 1; reason: this is the sharpness statement; the Bell-basis Lüders instrument is the paper's witness
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Remark 3.6, eqs. (3.9)-(3.11), p. 17

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit

namespace IntrinsicCutCost

open Matrix

/-- Remark 3.6 (arXiv:2609.39705v2, p. 17, eqs. (3.9)-(3.11)), primitive-dependent refinements of
Theorem 3.5 for an exact circuit and a region `L` (`b_L = |∂L|`, `ν_L` the largest matching of
boundary edges):
1. if every crossing operation is a CNOT, every nonzero trajectory has `g_L^{CNOT}(β) ≥ χ` and,
   for `b_L > 0`, the worst-case number of layers containing CNOTs is at least `χ/b_L`;
2. the same crossing count holds when every crossing operation is a CNOT, a CZ or an individual
   projective two-qubit Pauli measurement;
3. if every crossing operation is a unitary or an individual Pauli measurement,
   `χ ≤ 2 g_L^{unitary}(β) + g_L^{Pauli}(β)` (an operation that is a Pauli measurement is counted
   in the second term);
4. `g_L(β) ≤ depth(C) ν_L`, and for `ν_L > 0`, `depth(C) ≥ χ/(2ν_L)`;
5. sharpness: for two data qubits joined by one hardware edge and `S = ⟨XX, ZZ⟩`, `χ = 2`,
   `b_L = 1`, and some exact circuit of depth one exists (a joint Bell-basis Lüders
   measurement), so the factor `1/2` cannot be improved. -/
theorem remark_3_6 :
    (∀ {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
      (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (_hC : C.Commuting) (_hI : C.Indep)
      (c : HwCircuit G pos (Fin C.r → ZMod 2)) (_hex : c.IsExact C) (L : Finset V),
      (c.AllPrims (fun p => p.Crosses L → p.IsCNOT) →
          (∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
          (0 < (edgeBoundary G L).card →
            (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤
              c.worstLayersWith QOp.IsCNOT)) ∧
      (c.AllPrims (fun p => p.Crosses L → p.IsRankTwo) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
      (c.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤
            2 * c.crossWith L (fun p => p.IsUnitary ∧ ¬ p.IsPauliMeas) β +
              c.crossWith L QOp.IsPauliMeas β) ∧
      (∀ β, c.K β ≠ 0 → c.cross L β ≤ c.depth * bdryMatching G L) ∧
      (0 < bdryMatching G L →
        (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * bdryMatching G L) ≤ c.depth)) ∧
    (chi bellPairCode.space ({0} : Set (Fin 2)) = 2 ∧
      (edgeBoundary (⊤ : SimpleGraph (Fin 2)) {0}).card = 1 ∧
      ∃ c : HwCircuit (⊤ : SimpleGraph (Fin 2)) (Function.Embedding.refl (Fin 2))
          (Fin bellPairCode.r → ZMod 2),
        c.IsExact bellPairCode ∧ c.depth = 1 ∧ c.AllPrims QOp.IsTwoQubit) := by sorry

end IntrinsicCutCost
