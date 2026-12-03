-- Prove2me | Theorems.hex_cb.hex_ab.Thm_HKOT23_GKKT_haarBasis_map_mul_right
-- name    : HKOT23.GKKT.haarBasis_map_mul_right
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:27.504656+00:00
-- url     : https://prove2.me/theorems/cbab2606-5996-5137-b3aa-d198b22a0c9d
-- title:
--   A Haar basis law is invariant under right multiplication
-- statement:
--   Let $d\in\mathbb N$, let $H$ be a Haar basis in dimension $d$, and let $V\in\mathrm U(d)$ be fixed. The pushforward of its unitary law by right multiplication is unchanged:
--   $$(U\mapsto UV)_*H.\mathrm{law}=H.\mathrm{law}.$$
--
--   This supplies right-invariance identities for Haar columns and the Born-weighted uniform measurement distribution.
-- source:
--   Local proved source: [Solutions/HKOT23HaarRightInvariant.lean, lines 13–33](/home/krivi/internship/lean/Solutions/HKOT23HaarRightInvariant.lean:13) (source module Solutions.HKOT23HaarRightInvariant). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_55.hex_2c.Def_HKOT23Verified_HKOT23HaarRightInvariant
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TopologicalSpace
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis)
attribute [local instance] HKOT23.GKKT.haarRightSourceMeasurable

theorem HKOT23.GKKT.haarBasis_map_mul_right {d : ℕ} (H : HaarBasis d)
    (V : IncoherentPurity.Adaptive.Unitary d) : H.law.map (fun U => U*V)=H.law := by sorry
