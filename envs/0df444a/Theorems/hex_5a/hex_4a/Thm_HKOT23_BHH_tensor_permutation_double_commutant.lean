-- Prove2me | Theorems.hex_5a.hex_4a.Thm_HKOT23_BHH_tensor_permutation_double_commutant
-- name    : HKOT23.BHH.tensor_permutation_double_commutant
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:05.081861+00:00
-- url     : https://prove2.me/theorems/5a4a8cb8-76ef-5981-9e7d-41965bffbbe4
-- title:
--   Double commutant of the tensor permutation representation
-- statement:
--   Let $d,r\in\mathbb N$ and let $T$ act on $(\mathbb C^d)^{\otimes r}$. Suppose that for every operator $S$, commutation of $S$ with every tensor permutation $P_\pi$ implies commutation of $S$ with $T$. Then
--   $$T\in\operatorname{span}_{\mathbb C}\{P_\pi:\pi\in S_r\}.$$
--
--   This specializes the finite-group double-commutant theorem to tensor permutations.
-- source:
--   Local Lean source: `Solutions/HKOT23PermutationCommutant.lean`, lines 56–64 (module `Solutions.HKOT23PermutationCommutant`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_07.hex_ea.Def_HKOT23Verified_HKOT23PermutationCommutant
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_b4.hex_48.Thm_HKOT23_BHH_matrix_group_double_commutant
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem HKOT23.BHH.tensor_permutation_double_commutant {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ S : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ,
      (∀ π : Equiv.Perm (Fin r),Commute (permutationOp d r π) S) → Commute S T) :
    T ∈ Submodule.span ℂ (Set.range (permutationOp d r)) := by sorry
