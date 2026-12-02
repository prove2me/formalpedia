-- Prove2me | Theorems.hex_97.hex_af.Thm_HKOT23_GKKT_integral_uniformLaw_pure
-- name    : HKOT23.GKKT.integral_uniformLaw_pure
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:19.065363+00:00
-- url     : https://prove2.me/theorems/97af9868-ef65-56c4-bdc1-efa141ab5551
-- title:
--   Integration under the pure-state Born-weighted Haar law
-- statement:
--   Let $d\in\mathbb N$, let $H$ be a Haar basis law, let $u\in\mathbb C^d$, and let $g:\mathbb C^d\to\mathbb R$ be any function. The uniform measurement law associated with $uu^*$ satisfies
--   $$\int g(v)\,d\mathrm{uniformLaw}(H,uu^*)(v)=\int d\,\operatorname{Re}\operatorname{tr}(vv^*uu^*)\,g(v)\,d\mathrm{pureHaar}(H)(v).$$
--
--   No unit-norm hypothesis on $u$ is imposed here. This expresses a uniform measurement integral as a Born-weighted pure Haar integral.
-- source:
--   Local Lean source: `Solutions/HKOT23GKKTUniformScalarMoments.lean`, lines 32–52 (module `Solutions.HKOT23GKKTUniformScalarMoments`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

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
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)

theorem HKOT23.GKKT.integral_uniformLaw_pure {d : ℕ} (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (g : (Fin d → ℂ) → ℝ) :
    (∫ v, g v ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) =
      ∫ v, (d:ℝ)*(Matrix.trace (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp))).re*g v
        ∂pureHaar H := by sorry
