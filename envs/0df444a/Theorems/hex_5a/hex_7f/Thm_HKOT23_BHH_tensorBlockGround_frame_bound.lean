-- Prove2me | Theorems.hex_5a.hex_7f.Thm_HKOT23_BHH_tensorBlockGround_frame_bound
-- name    : HKOT23.BHH.tensorBlockGround_frame_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:27:01.369811+00:00
-- url     : https://prove2.me/theorems/5a7fc5f2-f432-5672-a1b7-ef67a7831da3
-- title:
--   Frame approximation of the actual ground projector on a split block
-- statement:
--   Let $n,m,k$ be natural numbers with $n+m\ge2$ and $(k+1)^2\le2^{n+m}$. Write $v_\pi$ for the normalized one-site permutation vectors for $\pi\in S_{k+1}$, and transport the actual Hamiltonian ground projector to the two consecutive word blocks of lengths $n,m$ using the explicitly ordered unitary word-joining map. Denote the transported projector by $G_{n,m,k}$. Then $$\left\|\sum_{\pi\in S_{k+1}} |v_\pi^{\otimes n}\rangle\langle v_\pi^{\otimes n}|\otimes |v_\pi^{\otimes m}\rangle\langle v_\pi^{\otimes m}|-G_{n,m,k}\right\|\le\frac{(k+1)^2}{2^{n+m}}.$$ The projector is defined from the actual spectral ground space; no projection-approximation hypothesis is assumed.
-- source:
--   BHH16 Eq. (58) and the permutation-frame estimates (54)-(55): https://arxiv.org/pdf/1208.0692v4. Supporting proof for HKOT23 Appendix C: https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_e4.hex_97.Def_HKOT23Verified_HKOT23TensorFrameTransport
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
import Theorems.hex_8a.hex_38.Thm_HKOT23_BHH_actual_ground_chain_frame_approximation
import Theorems.hex_34.hex_e1.Thm_HKOT23_BHH_wordTensorJoin_frame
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

theorem HKOT23.BHH.tensorBlockGround_frame_bound (n m : ℕ) (h : 2 ≤ n+m) (k : ℕ)
    (hk : ((k+1:ℕ):ℝ)^2 ≤ (2:ℝ)^(n+m)) :
    ‖(∑ π,TensorProduct.mapL
      (rankOne ℂ (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) n)
        (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) n))
      (rankOne ℂ (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) m)
        (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) m)))-HKOT23.BHH.tensorBlockGround n m h k‖ ≤
      ((k+1:ℕ):ℝ)^2/(2:ℝ)^(n+m) := by sorry
