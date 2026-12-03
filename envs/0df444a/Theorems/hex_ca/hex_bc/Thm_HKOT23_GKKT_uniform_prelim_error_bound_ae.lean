-- Prove2me | Theorems.hex_ca.hex_bc.Thm_HKOT23_GKKT_uniform_prelim_error_bound_ae
-- name    : HKOT23.GKKT.uniform_prelim_error_bound_ae
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:20:04.003361+00:00
-- url     : https://prove2.me/theorems/cabc254a-4fe0-5051-a9f8-4301192e633c
-- title:
--   An almost sure bound for the uniform preliminary estimator error
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, and let $u\in\mathbb C^d$ be unit with $\rho=uu^*$. For $n\ge1$ independent samples from $\mathrm{uniformLaw}(H,\rho)$, the preliminary estimator $L=\frac{d+1}{n}\sum_t v_tv_t^*-I_d$ satisfies
--   $$\|L-\rho\|_{\rm op}\le d+3\quad\text{almost surely}.$$
--
--   This supplies the essential boundedness hypothesis for the subsequent concentration-to-trace-moment theorem.
-- source:
--   Local Lean source: `Solutions/HKOT23UniformEstimatorBound.lean`, lines 43–59 (module `Solutions.HKOT23UniformEstimatorBound`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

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
import Theorems.hex_a9.hex_00.Thm_HKOT23_GKKT_pureHaar_unit_support
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_83.hex_6e.Thm_HKOT23_GKKT_uniform_scalar_mean_zero
import Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw pureHaar HaarBasis)

theorem HKOT23.GKKT.uniform_prelim_error_bound_ae {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))),
      ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ (d:ℝ)+3 := by sorry
