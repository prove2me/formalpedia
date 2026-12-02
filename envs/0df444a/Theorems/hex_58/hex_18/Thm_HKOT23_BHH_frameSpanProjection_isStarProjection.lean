-- Prove2me | Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
-- name    : HKOT23.BHH.frameSpanProjection_isStarProjection
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:04.145268+00:00
-- url     : https://prove2.me/theorems/58185c9b-6db0-5a3d-b938-5512d035d65b
-- title:
--   The projection onto a frame span is an orthogonal projection
-- statement:
--   Let $E$ be a finite-dimensional complex inner-product space, $J$ any indexing type, and $v:J\to E$ any family of vectors. The continuous operator $P=\operatorname{frameSpanProjection}(v)$, defined as the orthogonal projection onto the complex linear span of the family, satisfies
--   $$P^*=P,\qquad P^2=P.$$
--
--   This makes the projection properties available when identifying frame spans with Hamiltonian ground spaces.
-- source:
--   Local proved source: [Solutions/HKOT23FrameSpanProjection.lean, lines 55–59](/home/krivi/internship/lean/Solutions/HKOT23FrameSpanProjection.lean:55) (source module Solutions.HKOT23FrameSpanProjection). BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.frameSpanProjection_isStarProjection {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : J → E) : IsStarProjection (HKOT23.BHH.frameSpanProjection v) := by sorry
