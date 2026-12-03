-- Prove2me | Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
-- name    : HKOT23.BHH.frameSpanProjection_conj
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:33.999165+00:00
-- url     : https://prove2.me/theorems/a8380dfe-ddbc-5f3c-88d8-ea9d66364ea3
-- title:
--   Transport of frame span projections by a linear isometry
-- statement:
--   Let $E,F$ be finite-dimensional complex inner product spaces, let $e:E\simeq F$ be a surjective linear isometry, and let $(v_j)_{j\in J}$ be any indexed family in $E$. Then
--   $$eP_{\operatorname{span}\{v_j\}}e^{-1}=P_{\operatorname{span}\{e(v_j)\}}.$$
--
--   Here both sides are continuous operators on $F$. This permits frame projections to be transported through the tensor and coordinate isometries used for chain spaces.
-- source:
--   Local Lean source: `Solutions/HKOT23FrameProjectionTransport.lean`, lines 24–42 (module `Solutions.HKOT23FrameProjectionTransport`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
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
import Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.frameSpanProjection_conj {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (v : J → E) :
    e.conjStarAlgEquiv (HKOT23.BHH.frameSpanProjection v)=HKOT23.BHH.frameSpanProjection (fun j => e (v j)) := by sorry
