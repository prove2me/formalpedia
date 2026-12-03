-- Prove2me | Theorems.hex_cf.hex_6a.Thm_HKOT23_measuredPair_haar_column_law
-- name    : HKOT23.measuredPair_haar_column_law
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:10:33.323064+00:00
-- url     : https://prove2.me/theorems/cf6a0d78-04d5-506b-b0ee-90baf2f533d2
-- title:
--   The Haar measured-column law is the uniform pure-state measurement law
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis, and let $u\in\mathbb C^d$ be a unit vector. Sample $(U,j)$ from $\operatorname{measuredPairLaw}(\operatorname{haarReferenceLaw}(H),u)$ and output the selected column $v=Ue_j$. Its distribution is exactly
--   $$((U,j)\mapsto Ue_j)_*\operatorname{measuredPairLaw}(\operatorname{haarReferenceLaw}(H),u)=\operatorname{uniformLaw}(H,uu^*).$$
--
--   This identifies the actual measured-column distribution with the uniform-POVM law used by the Haar-reference estimates.
-- source:
--   Local proved source: [Solutions/HKOT23HaarOutcomeLaw.lean, lines 10–36](/home/krivi/internship/lean/Solutions/HKOT23HaarOutcomeLaw.lean:10) (source module Solutions.HKOT23HaarOutcomeLaw). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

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
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_59.hex_c0.Thm_HKOT23_measuredPair_haar_expectation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.measuredPair_haar_column_law {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) :
    (HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u).map
      (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d => fun i => z.1.val i z.2) =
      IncoherentPurity.Adaptive.uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)) := by sorry
