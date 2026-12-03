-- Prove2me | Theorems.hex_a9.hex_00.Thm_HKOT23_GKKT_pureHaar_unit_support
-- name    : HKOT23.GKKT.pureHaar_unit_support
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:30.750403+00:00
-- url     : https://prove2.me/theorems/a900a044-1f2d-51c0-bec6-268ed9b22a11
-- title:
--   The pure Haar vector law is supported on unit vectors
-- statement:
--   Let $d\ge1$ and let $H$ be a Haar basis law in dimension $d$. Then
--   $$\|v\|_2=1\quad\text{for }\mathrm{pureHaar}(H)\text{-almost every }v\in\mathbb C^d.$$
--
--   This supplies the almost-everywhere normalization needed when integrating vector inequalities under the pure Haar law.
-- source:
--   Local Lean source: `Solutions/HKOT23PureHaarSupport.lean`, lines 16–30 (module `Solutions.HKOT23PureHaarSupport`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)

theorem HKOT23.GKKT.pureHaar_unit_support {d : ℕ} (hd : 0 < d) (H : HaarBasis d) :
    ∀ᵐ v ∂pureHaar H, ‖WithLp.toLp 2 v‖ = (1:ℝ) := by sorry
