-- Prove2me | Theorems.hex_bb.hex_57.Thm_HKOT23_BHH_pureHaar_tensor_trace_one
-- name    : HKOT23.BHH.pureHaar_tensor_trace_one
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:18.843275+00:00
-- url     : https://prove2.me/theorems/bb577615-c3f3-58ed-ac8f-88b84c51aafd
-- title:
--   Trace normalization of the pure Haar tensor moment
-- statement:
--   For every $d\ge1$, Haar basis law $H$ in dimension $d$, and $r\in\mathbb N$, let $M_r=\mathbb E_{v\sim\mathrm{pureHaar}(H)}(vv^*)^{\otimes r}$ denote the entrywise tensor moment matrix. Then
--   $$\operatorname{tr}M_r=1.$$
--
--   This supplies the trace normalization needed to determine the scalar in its symmetric permutation-sum representation.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarSymmetricNormalizer.lean`, lines 47–59 (module `Solutions.HKOT23HaarSymmetricNormalizer`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_f6.hex_bf.Def_HKOT23Verified_HKOT23BHHTracePermutationSum
import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_a9.hex_00.Thm_HKOT23_GKKT_pureHaar_unit_support
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem HKOT23.BHH.pureHaar_tensor_trace_one {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    (HKOT23.BHH.pureHaarTensorMatrix H r).trace=1 := by sorry
