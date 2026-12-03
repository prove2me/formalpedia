-- Prove2me | Theorems.hex_64.hex_84.Thm_HKOT23_BHH_pureHaar_unitary_invariant
-- name    : HKOT23.BHH.pureHaar_unitary_invariant
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:24.314598+00:00
-- url     : https://prove2.me/theorems/6484d6df-d114-5307-a6c2-219799661619
-- title:
--   Unitary invariance of the pure Haar vector law
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law in dimension $d$, and let $U\in\mathrm U(d)$. The pushforward of the pure Haar law under multiplication by $U$ is unchanged:
--   $$(v\mapsto Uv)_*\mathrm{pureHaar}(H)=\mathrm{pureHaar}(H).$$
--
--   This invariance forces its tensor moment matrices to commute with all unitary tensor powers.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarMomentInvariance.lean`, lines 14–30 (module `Solutions.HKOT23HaarMomentInvariance`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_10.hex_dc.Def_HKOT23Verified_HKOT23HaarMomentInvariance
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem HKOT23.BHH.pureHaar_unitary_invariant {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (U : IncoherentPurity.Adaptive.Unitary d) :
    (pureHaar H).map (fun v => U.val.mulVec v)=pureHaar H := by sorry
