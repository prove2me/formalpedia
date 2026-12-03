-- Prove2me | Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
-- name    : HKOT23.BHH.wordTensorJoin_tensorVector
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:06.667457+00:00
-- url     : https://prove2.me/theorems/af2a8adc-6ac3-51c2-925b-1cfd23dce8c1
-- title:
--   Joining tensor-word coordinates concatenates identical tensor powers
-- statement:
--   Let $I$ be finite, let $v\in\mathbb C^I$, and let $n,m\in\mathbb N$. Write $v^{\otimes q}$ for the tensor vector whose word coordinate is the product of the corresponding $q$ coordinates of $v$, and let $J_{n,m}$ be the project's word-coordinate joining isometry. Then
--   $$J_{n,m}\bigl(v^{\otimes n}\otimes v^{\otimes m}\bigr)=v^{\otimes(n+m)}.$$
--
--   This gives the exact compatibility of the chain coordinate isometry with the frame-generating tensor vectors.
-- source:
--   Local Lean source: `Solutions/HKOT23WordTensorCoordinates.lean`, lines 37–46 (module `Solutions.HKOT23WordTensorCoordinates`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.wordTensorJoin_tensorVector {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℂ I) (n m : ℕ) :
    HKOT23.BHH.wordTensorJoin n m (HKOT23.BHH.tensorVector v n ⊗ₜ[ℂ] HKOT23.BHH.tensorVector v m)=HKOT23.BHH.tensorVector v (n+m) := by sorry
