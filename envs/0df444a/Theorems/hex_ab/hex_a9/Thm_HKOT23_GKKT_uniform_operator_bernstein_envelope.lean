-- Prove2me | Theorems.hex_ab.hex_a9.Thm_HKOT23_GKKT_uniform_operator_bernstein_envelope
-- name    : HKOT23.GKKT.uniform_operator_bernstein_envelope
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:21:59.953959+00:00
-- url     : https://prove2.me/theorems/aba9d1f0-50d3-5d9f-b130-2b6f5c9f538c
-- title:
--   An explicit operator Bernstein envelope for uniform pure-state measurements
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis, and let $u\in\mathbb C^d$ be a unit vector. Take $n\ge1$ independent outcomes $v_1,\ldots,v_n$ with law $\operatorname{uniformLaw}(H,uu^*)$. Let $\widehat L=\operatorname{prelim}(v_1,\ldots,v_n)$ be the preliminary estimator. For every $r\ge0$,
--   $$\mathbb P\{\|\widehat L-uu^*\|_{\mathrm{op}}>r\}\le81^{d+1}\exp\left(-\frac n{456}\min(r^2,r)\right).$$
--
--   This provides the dimension-dependent Haar-reference concentration envelope from which even moments are derived.
-- source:
--   Local proved source: [Solutions/HKOT23UniformBernsteinEnvelope.lean, lines 24–53](/home/krivi/internship/lean/Solutions/HKOT23UniformBernsteinEnvelope.lean:24) (source module Solutions.HKOT23UniformBernsteinEnvelope). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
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
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_a5.hex_41.Thm_HKOT23_GKKT_uniform_operator_concentration
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_83.hex_6e.Thm_HKOT23_GKKT_uniform_scalar_mean_zero
import Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (uniformLaw HaarBasis prelim)

theorem HKOT23.GKKT.uniform_operator_bernstein_envelope {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi (fun _ : Fin n => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))).real
      {x | r < ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖} ≤
      (81:ℝ)^(d+1)*Real.exp (-((n:ℝ)/456)*min (r^2) r) := by sorry
