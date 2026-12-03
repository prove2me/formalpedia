-- Prove2me | Theorems.hex_d3.hex_01.Thm_HKOT23_averagedMoment_mconv
-- name    : HKOT23.averagedMoment_mconv
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:47.577364+00:00
-- url     : https://prove2.me/theorems/d301799c-09f2-58d6-81cd-a2171dc072b4
-- title:
--   Averaged moment operators multiply under measure convolution
-- statement:
--   Let $d,k\in\mathbb N$ and let $\mu,\nu$ be probability measures on $\mathrm U(d)$. Let $M_k(\mu)=\operatorname{averagedMoment}(d,k,\mu)$ be the average of the formalized unitary moment representation, whose tensor order is $k+1$. Then
--   $$M_k(\mu*\nu)=M_k(\mu)M_k(\nu),$$
--   where $*$ denotes multiplicative convolution and the product on the right is operator composition.
--
--   This relates repeated random-walk convolution to powers of the one-step moment operator.
-- source:
--   Local proved source: [Solutions/HKOT23MomentConvolution.lean, lines 24–40](/home/krivi/internship/lean/Solutions/HKOT23MomentConvolution.lean:24) (source module Solutions.HKOT23MomentConvolution). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
set_option maxHeartbeats 200000
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.averagedMoment_mconv (d k : ℕ)
    (μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    averagedMoment d k (μ.mconv ν)=averagedMoment d k μ*averagedMoment d k ν := by sorry
