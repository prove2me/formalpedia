-- Prove2me | Theorems.hex_5b.hex_1d.Thm_HKOT23_BHH_fix_finite_columns
-- name    : HKOT23.BHH.fix_finite_columns
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:49.278251+00:00
-- url     : https://prove2.me/theorems/5b1d5198-2636-5db6-a34c-c939b51b6e86
-- title:
--   Correcting finitely many columns by elements of a two-level subgroup
-- statement:
--   Let $A$ be a finite set with at least two elements, and let $K\le\mathrm U(\mathbb C^A)$ contain every unitary that acts as an arbitrary $2\times2$ unitary on any two coordinate vectors and as the identity on the others. For any finite $s\subseteq A$ and any $U\in\mathrm U(\mathbb C^A)$, there exists $W\in K$ such that
--   $$WUe_i=e_i\qquad(i\in s),$$
--   where $e_i$ denotes the $i$th standard basis vector.
--
--   This column-correction induction yields exact synthesis of a unitary from two-level rotations.
-- source:
--   Local proved source: [Solutions/HKOT23ReckElimination.lean, lines 9–69](/home/krivi/internship/lean/Solutions/HKOT23ReckElimination.lean:9) (source module Solutions.HKOT23ReckElimination). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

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
import Theorems.hex_c3.hex_0c.Thm_HKOT23_BHH_eliminate_vector_coordinates
import Theorems.hex_d2.hex_e9.Thm_HKOT23_BHH_phase_on_coordinate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.fix_finite_columns {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (s : Finset α) (U : Matrix.unitaryGroup α ℂ) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧
      ∀ i ∈ s,(W*U).val*ᵥ(Pi.single i (1:ℂ))=Pi.single i 1 := by sorry
