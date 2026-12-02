-- Prove2me | Theorems.hex_70.hex_2b.Thm_HKOT23_BHH_permutation_mul_matrix
-- name    : HKOT23.BHH.permutation_mul_matrix
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:05.165775+00:00
-- url     : https://prove2.me/theorems/702b1e6d-980b-59b5-8b94-ca9e09709063
-- title:
--   Left multiplication by a tensor permutation reindexes rows
-- statement:
--   Let $d,r\in\mathbb N$, let $\pi\in S_r$, and let $M$ be a matrix indexed by words $i,j:\{0,\ldots,r-1\}\to\{0,\ldots,d-1\}$. If $P_\pi$ is the project's tensor-factor permutation operator, then
--   $$(P_\pi M)_{i,j}=M_{i\circ\pi,j}.$$
--
--   This fixes the row-reindexing convention for the permutation commutant calculations.
-- source:
--   Local Lean source: `Solutions/HKOT23PermutationCommutant.lean`, lines 16–29 (module `Solutions.HKOT23PermutationCommutant`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem HKOT23.BHH.permutation_mul_matrix {d r : ℕ} (π : Equiv.Perm (Fin r))
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (i j : Fin r → Fin d) :
    (permutationOp d r π*M) i j=M (i ∘ π) j := by sorry
