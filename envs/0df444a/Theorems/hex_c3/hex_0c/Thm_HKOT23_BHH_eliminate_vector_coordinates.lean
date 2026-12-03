-- Prove2me | Theorems.hex_c3.hex_0c.Thm_HKOT23_BHH_eliminate_vector_coordinates
-- name    : HKOT23.BHH.eliminate_vector_coordinates
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:34.814363+00:00
-- url     : https://prove2.me/theorems/c30c177f-3528-598c-881a-11ca5d41250c
-- title:
--   Eliminating selected vector coordinates with two-level rotations
-- statement:
--   Let $A$ be a finite set and $K\le\mathrm U(\mathbb C^A)$. Assume that, for every pair of distinct coordinate vectors and every $2\times2$ unitary, $K$ contains the unitary acting by that matrix on their span and identically on the remaining coordinates. Fix $i\in A$, a finite $s\subseteq A$ with $i\notin s$, and $v\in\mathbb C^A$. There exists $W\in K$ such that
--   $$ (Wv)_j=0\quad(j\in s),\qquad We_q=e_q\quad(q\notin\{i\}\cup s),$$
--   where $e_q$ is the $q$th coordinate vector.
--
--   This is the coordinate-elimination step proving that two-level rotations generate all unitaries.
-- source:
--   Local proved source: [Solutions/HKOT23TwoLevelElimination.lean, lines 64–97](/home/krivi/internship/lean/Solutions/HKOT23TwoLevelElimination.lean:64) (source module Solutions.HKOT23TwoLevelElimination). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

import Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_75.hex_d7.Thm_HKOT23_BHH_eliminate_one_coordinate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.eliminate_vector_coordinates {α : Type*} [Fintype α] [DecidableEq α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (i : α) (s : Finset α) (hi : i ∉ s) (v : α → ℂ) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧
      (∀ j ∈ s,(W.val*ᵥv) j=0) ∧
      (∀ k,k ∉ insert i s → W.val*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1) := by sorry
