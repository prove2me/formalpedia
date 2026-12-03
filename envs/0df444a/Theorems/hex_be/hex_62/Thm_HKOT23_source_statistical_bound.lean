-- Prove2me | Theorems.hex_be.hex_62.Thm_HKOT23_source_statistical_bound
-- name    : HKOT23.source_statistical_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:31:06.30465+00:00
-- url     : https://prove2.me/theorems/be62477d-146e-5aed-861d-5f135f335fa5
-- title:
--   An explicit conditional statistical bound for approximate Haar measurements
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis, let $\mu$ be a probability measure on $\mathrm U(d)$, and let $u\in\mathbb C^d$ be a unit vector. Let $0<r\le1$ and let $m\in\mathbb N$ satisfy $m\ge16\cdot145920\cdot204d/r^2$. Put
--   $$p=\lceil204(\log d+1)\rceil,\qquad\lambda=\frac{(d^{-100}/2)r^{2p}}{(d+1+md^2)^{2p}m\sqrt d}.$$
--   Suppose $\|M_s(\mu)-M_s(H)\|\le\lambda$ for every natural index $s\le2p$, where $M_s$ is $\operatorname{averagedMoment}(d,s,\cdot)$, of tensor order $s+1$, and $H$ denotes the reference Haar law. For $m$ independent Born-weighted basis/outcome pairs from $\mu$, with columns $v_t=U_te_{j_t}$ and estimator $L=(d+1)m^{-1}\sum_tv_tv_t^*-I$,
--   $$\mathbb P\{\|uu^*-L\|_{\mathrm{op}}>r\}\le d^{-100}.$$
--
--   This proves the statistical component conditional on the specified moment accuracy; it is a supporting result for the open Appendix C synthesis target.
-- source:
--   Local proved source: [Solutions/HKOT23SourceStatisticalBound.lean, lines 10–50](/home/krivi/internship/lean/Solutions/HKOT23SourceStatisticalBound.lean:10) (source module Solutions.HKOT23SourceStatisticalBound). HKOT23 Appendix C statistical estimate conditional on the explicitly stated ensemble moment accuracy; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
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
import Theorems.hex_5e.hex_73.Thm_HKOT23_source_logarithmic_order
import Theorems.hex_2b.hex_87.Thm_HKOT23_tpe_actual_tail_of_parameters
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.source_statistical_bound {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hSamples : 16*145920*(204*(d:ℝ))/r^2 ≤ (m:ℝ)) :
    let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
    let lam := (((1/(d:ℝ)^100)/2)*r^(2*p))/
      (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
    (∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) →
    (HKOT23.measuredBatchLaw m μ u).real
      {x | r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)‖} ≤ 1/(d:ℝ)^100 := by sorry
