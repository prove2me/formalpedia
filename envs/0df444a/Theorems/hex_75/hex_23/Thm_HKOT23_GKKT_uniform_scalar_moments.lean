-- Prove2me | Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
-- name    : HKOT23.GKKT.uniform_scalar_moments
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:17:57.94351+00:00
-- url     : https://prove2.me/theorems/75237c59-4df3-5bf4-b74f-1173a8a50188
-- title:
--   Factorial scalar moments for the uniform pure-state measurement law
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, and let $u,z\in\mathbb C^d$ be unit vectors. For $v\sim\mathrm{uniformLaw}(H,uu^*)$, define the centered real observation
--   $$Y(v)=(d+1)|\langle z,v\rangle|^2-\bigl(1+|\langle u,z\rangle|^2\bigr).$$
--   For every integer $p\ge2$,
--   $$\mathbb E|Y|^p\le27\,6^{p-2}p!.$$
--
--   This verifies the moment hypothesis of the scalar Bernstein theorem for every unit quadratic-form test.
-- source:
--   Local Lean source: `Solutions/HKOT23GKKTUniformScalarMoments.lean`, lines 54–102 (module `Solutions.HKOT23GKKTUniformScalarMoments`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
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
import Theorems.hex_60.hex_21.Thm_HKOT23_GKKT_abs_pure_trace_pairing_le
import Theorems.hex_2a.hex_ac.Thm_HKOT23_GKKT_haar_tensor_pairing_bound
import Theorems.hex_97.hex_af.Thm_HKOT23_GKKT_integral_uniformLaw_pure
import Theorems.hex_a9.hex_00.Thm_HKOT23_GKKT_pureHaar_unit_support
import Theorems.hex_4f.hex_27.Thm_HKOT23_GKKT_scalarCenter_traceNorm_le_three
import Theorems.hex_2b.hex_fd.Thm_HKOT23_GKKT_scalarObservation_trace_formula
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem HKOT23.GKKT.uniform_scalar_moments {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1)
    (p : ℕ) (hp : 2 ≤ p) :
    (∫ v, |HKOT23.GKKT.scalarObservation u z (WithLp.toLp 2 v)|^p
      ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by sorry
