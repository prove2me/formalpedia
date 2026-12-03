-- Prove2me | Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
-- name    : HKOT23.GKKT.uniform_pure_probability
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:39.412361+00:00
-- url     : https://prove2.me/theorems/7e6cd719-57d0-550f-bfea-7ac535397e19
-- title:
--   The pure-state uniform measurement law is a probability measure
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, and let $u\in\mathbb C^d$ have norm one. The measure $\mathrm{uniformLaw}(H,uu^*)$, obtained by weighting $\mathrm{pureHaar}(H)$ with density $d\,\operatorname{Re}\operatorname{tr}(uu^*vv^*)$, is a probability measure:
--   $$\mathrm{uniformLaw}(H,uu^*)(\mathbb C^d)=1.$$
--
--   This justifies treating independent samples from that Born-weighted law as a probability experiment.
-- source:
--   Local Lean source: `Solutions/HKOT23UniformLawProbability.lean`, lines 14–47 (module `Solutions.HKOT23UniformLawProbability`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_57.hex_ca.Def_HKOT23Verified_HKOT23HaarColumnIntegrals
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_72.hex_ae.Def_HKOT23Verified_HKOT23UniformLawProbability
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_29.hex_54.Thm_HKOT23_GKKT_haarBasis_column_law
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_20.hex_df.Thm_HKOT23_GKKT_uniform_pure_expectation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis uniformLaw)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem HKOT23.GKKT.uniform_pure_probability {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) :
    IsProbabilityMeasure (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by sorry
