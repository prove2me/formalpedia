-- Prove2me | Theorems.hex_bc.hex_1d.Thm_HKOT23_BHH_tensorBlockGround_isStarProjection
-- name    : HKOT23.BHH.tensorBlockGround_isStarProjection
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:01.544141+00:00
-- url     : https://prove2.me/theorems/bc1d0bbb-1c82-51c8-9aeb-78be32b3c7c3
-- title:
--   The tensor-coordinate block ground operator is an orthogonal projection
-- statement:
--   Let $n,m,k\in\mathbb N$ with $n+m\ge2$. The operator $G=\operatorname{tensorBlockGround}(n,m,k)$ is the spectral ground projector of the $(n+m)$-qubit local moment Hamiltonian, transported to the tensor product of the chain coefficient spaces for blocks of lengths $n$ and $m$. It satisfies
--   $$G^*=G,\qquad G^2=G.$$
--   The moment tensor order is $k+1$.
--
--   This supplies projection properties in the split coordinates used for the overlapping-block mixing argument.
-- source:
--   Local proved source: [Solutions/HKOT23TensorGroundFrameBound.lean, lines 52–62](/home/krivi/internship/lean/Solutions/HKOT23TensorGroundFrameBound.lean:52) (source module Solutions.HKOT23TensorGroundFrameBound). BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_74.hex_ff.Def_HKOT23Verified_HKOT23TensorGroundFrameBound
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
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
import Theorems.hex_5b.hex_44.Thm_HKOT23_BHH_spectralComplement_range
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.groundWordTensorNorm
attribute [local instance] HKOT23.BHH.groundWordTensorInner
attribute [local instance] HKOT23.BHH.groundWordTensorComplete

theorem HKOT23.BHH.tensorBlockGround_isStarProjection (n m : ℕ) (h : 2 ≤ n+m) (k : ℕ) :
    IsStarProjection (HKOT23.BHH.tensorBlockGround n m h k) := by sorry
