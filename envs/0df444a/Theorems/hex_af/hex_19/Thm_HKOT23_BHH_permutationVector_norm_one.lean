-- Prove2me | Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
-- name    : HKOT23.BHH.permutationVector_norm_one
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:57.339907+00:00
-- url     : https://prove2.me/theorems/af197a9b-695f-50b5-ade1-09c41243e4f0
-- title:
--   Normalized permutation vectorizations have unit norm
-- statement:
--   Let $d\ge1$, $r\in\mathbb N$, and $\sigma\in S_r$. If $P_\sigma$ is the permutation matrix acting on $(\mathbb C^d)^{\otimes r}$, define $v_\sigma=d^{-r/2}\operatorname{vec}(P_\sigma)$ in the Euclidean coefficient space indexed by pairs of length-$r$ words. Then
--   $$\|v_\sigma\|_2=1.$$
--   This is the vector denoted $\operatorname{permutationVector}(d,r,\sigma)$ in the formalization.
--
--   Normalization makes the associated rank-one maps orthogonal projections and fixes the diagonal of the Gram matrix.
-- source:
--   Local proved source: [Solutions/HKOT23BHHGramRows.lean, lines 73–89](/home/krivi/internship/lean/Solutions/HKOT23BHHGramRows.lean:73) (source module Solutions.HKOT23BHHGramRows). Local normalization lemma for the permutation vectors in the BHH16 Gram calculation; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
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
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_47.hex_0d.Thm_HKOT23_GKKT_permutationOp_unitary
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)

theorem HKOT23.BHH.permutationVector_norm_one {d : ℕ} (hd : 0 < d) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    ‖HKOT23.BHH.permutationVector d r σ‖=1 := by sorry
