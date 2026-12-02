-- Prove2me | Theorems.hex_cc.hex_ce.Thm_HKOT23_GKKT_symmetric_average_norm_le_one
-- name    : HKOT23.GKKT.symmetric_average_norm_le_one
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:37:35.570781+00:00
-- url     : https://prove2.me/theorems/cccee503-d85a-5630-915a-0ec81fc6a226
-- title:
--   The averaged tensor permutation operator is a contraction
-- statement:
--   For every positive dimension $d$ and every $r\in\mathbb N$, let $P_\pi$ be the tensor-factor permutation operators on $(\mathbb C^d)^{\otimes r}$. Then
--   $$\left\|\frac1{r!}\sum_{\pi\in S_r}P_\pi\right\|_{\rm op}\le1.$$
--
--   This bounds the symmetrizing average in the Haar tensor-pairing analysis.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarFrame.lean`, lines 39–56 (module `Solutions.HKOT23HaarFrame`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_47.hex_0d.Thm_HKOT23_GKKT_permutationOp_unitary
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.symmetric_average_norm_le_one (d r : ℕ) (hd : 0 < d) :
    ‖(1/(r.factorial:ℝ)) • (∑ π : Equiv.Perm (Fin r),
      IncoherentPurity.Adaptive.permutationOp d r π)‖ ≤ 1 := by sorry
