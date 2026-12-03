-- Prove2me | Theorems.hex_a5.hex_41.Thm_HKOT23_GKKT_uniform_operator_concentration
-- name    : HKOT23.GKKT.uniform_operator_concentration
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:19:58.483658+00:00
-- url     : https://prove2.me/theorems/a54115e7-9961-593e-9b56-a9e43e8edf53
-- title:
--   Operator concentration of the uniform pure-state estimator
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, let $u\in\mathbb C^d$ be unit, and put $\rho=uu^*$. For $n\ge1$ independent samples $v_t\sim\mathrm{uniformLaw}(H,\rho)$, define $L=\frac{d+1}{n}\sum_t v_tv_t^*-I_d$. For every $\varepsilon>0$,
--   $$\Pr\{\|L-\rho\|_{\rm op}>\varepsilon\}\le2\,9^{2d}\exp\left(-\frac{n\varepsilon^2}{432+24\varepsilon}\right).$$
--
--   This combines scalar Bernstein tails with a quarter-net of the complex unit sphere.
-- source:
--   Local Lean source: `Solutions/HKOT23UniformOperatorConcentration.lean`, lines 15–86 (module `Solutions.HKOT23UniformOperatorConcentration`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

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
import Theorems.hex_a4.hex_0d.Thm_HKOT23_GKKT_exists_quarter_sphere_net
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_6e.hex_c3.Thm_HKOT23_GKKT_quarter_net_operator_bound
import Theorems.hex_24.hex_02.Thm_HKOT23_GKKT_scalar_bernstein_two_sided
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
open IncoherentPurity.Adaptive (uniformLaw HaarBasis prelim)

theorem HKOT23.GKKT.uniform_operator_concentration {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (n : ℕ) (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    (Measure.pi (fun _ : Fin n => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))).real
      {x | eps < ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖} ≤
      2*(9:ℝ)^(2*d)*Real.exp (-(n:ℝ)*eps^2/(432+24*eps)) := by sorry
