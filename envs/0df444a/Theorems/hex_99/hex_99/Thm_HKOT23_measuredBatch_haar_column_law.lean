-- Prove2me | Theorems.hex_99.hex_99.Thm_HKOT23_measuredBatch_haar_column_law
-- name    : HKOT23.measuredBatch_haar_column_law
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:23.902804+00:00
-- url     : https://prove2.me/theorems/99995a4c-1e30-5e46-8ba1-72e9492b9044
-- title:
--   A Haar measured batch induces independent uniform-law columns
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, let $u\in\mathbb C^d$ be unit with $\rho=uu^*$, and let $m\in\mathbb N$. Draw $m$ independent pairs $(V_t,J_t)$ from the Haar-reference measured-batch law, including their conditional Born outcome weights. Under the map sending each pair to its selected column $v_t=V_te_{J_t}$, the pushforward law is
--   $$\mathrm{Law}(v_0,\ldots,v_{m-1})=\mathrm{uniformLaw}(H,\rho)^{\otimes m}.$$
--
--   This transfers the uniform-vector estimator bounds to the actual Haar basis-and-outcome experiment.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarBatchLaw.lean`, lines 9–32 (module `Solutions.HKOT23HaarBatchLaw`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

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
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_cf.hex_6a.Thm_HKOT23_measuredPair_haar_column_law
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.measuredBatch_haar_column_law {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (m : ℕ) :
    (HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u).map
      (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
        fun t i => (x t).1.val i (x t).2) =
      Measure.pi (fun _ : Fin m => IncoherentPurity.Adaptive.uniformLaw H
        (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by sorry
