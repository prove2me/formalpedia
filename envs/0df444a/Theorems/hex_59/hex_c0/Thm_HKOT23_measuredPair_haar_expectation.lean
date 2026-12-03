-- Prove2me | Theorems.hex_59.hex_c0.Thm_HKOT23_measuredPair_haar_expectation
-- name    : HKOT23.measuredPair_haar_expectation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:44.648292+00:00
-- url     : https://prove2.me/theorems/59c09d41-dd2a-52ee-a5a2-4b0e49f1c7dd
-- title:
--   Haar measured-column integrals equal uniform-law integrals
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, let $u\in\mathbb C^d$, and let $f:\mathbb C^d\to\mathbb C$ be continuous. For the Haar-reference measured-pair measure,
--   $$\int f(Ve_j)\,d\mathrm{measuredPairLaw}(\mathrm{haarReferenceLaw}(H),u)(V,j)=\int f(v)\,d\mathrm{uniformLaw}(H,uu^*)(v).$$
--
--   The vector $u$ need not be normalized. This is the single-pair integral identity underlying equality of the selected-column laws.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarMeasuredPair.lean`, lines 19–52 (module `Solutions.HKOT23HaarMeasuredPair`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_57.hex_ca.Def_HKOT23Verified_HKOT23HaarColumnIntegrals
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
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
import Theorems.hex_20.hex_df.Thm_HKOT23_GKKT_uniform_pure_expectation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.measuredPair_haar_expectation {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d) (u : EuclideanSpace ℂ (Fin d))
    {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    (∫ z : Matrix.unitaryGroup (Fin d) ℂ × Fin d, f (fun i => z.1.val i z.2)
      ∂HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u) =
      (∫ v, f v ∂IncoherentPurity.Adaptive.uniformLaw H
        (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by sorry
