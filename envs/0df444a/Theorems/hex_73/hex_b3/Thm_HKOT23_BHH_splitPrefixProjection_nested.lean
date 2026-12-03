-- Prove2me | Theorems.hex_73.hex_b3.Thm_HKOT23_BHH_splitPrefixProjection_nested
-- name    : HKOT23.BHH.splitPrefixProjection_nested
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:44.960525+00:00
-- url     : https://prove2.me/theorems/73b3ef8e-7515-5077-ad43-ea04e999a2d2
-- title:
--   The split global span projection is nested in the prefix projection
-- statement:
--   Let $I$ be finite, let $(v_j)_{j\in J}\subseteq\mathbb C^I$ be any family, and let $n,\ell\in\mathbb N$. On the tensor blocks of lengths $n,\ell,1$, let $P_{\rm pre}$ project onto the span of $v_j^{\otimes n}\otimes v_j^{\otimes\ell}$ on the first two blocks and act as the identity on the last. Let $P_{\rm all}$ project onto the span of $v_j^{\otimes n}\otimes v_j^{\otimes\ell}\otimes v_j$. Then
--   $$P_{\rm pre}P_{\rm all}=P_{\rm all}.$$
--
--   No normalization of the family is assumed. This supplies the nesting identity for split ground-space projections.
-- source:
--   Local Lean source: `Solutions/HKOT23SplitGroundProjections.lean`, lines 73–85 (module `Solutions.HKOT23SplitGroundProjections`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_34.hex_01.Thm_HKOT23_BHH_projection_mul_of_fixes_frame
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
attribute [local instance] HKOT23.BHH.splitGroundNorm
attribute [local instance] HKOT23.BHH.splitGroundInner
attribute [local instance] HKOT23.BHH.splitGroundComplete
attribute [local instance] HKOT23.BHH.splitGroundLeftNorm
attribute [local instance] HKOT23.BHH.splitGroundLeftInner
attribute [local instance] HKOT23.BHH.splitGroundLeftComplete

theorem HKOT23.BHH.splitPrefixProjection_nested {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) :
    HKOT23.BHH.splitPrefixProjection v n ell*HKOT23.BHH.splitGlobalProjection v n ell=HKOT23.BHH.splitGlobalProjection v n ell := by sorry
