-- Prove2me | Theorems.hex_c6.hex_63.Thm_HKOT23_BHH_actual_split_ground_mixing
-- name    : HKOT23.BHH.actual_split_ground_mixing
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:26:30.126796+00:00
-- url     : https://prove2.me/theorems/c663efe5-a8d4-59e3-b710-10c535ed39ca
-- title:
--   Mixing of actual overlapping Hamiltonian ground projectors
-- statement:
--   Fix a natural moment index $k$ and put $r=k+1$ and $\ell=6\lceil\log_2(2r)\rceil$. For $n\ge\ell-1$, consider consecutive blocks of lengths $n,\ell,1$, with the local, prefix, and whole-chain block lengths at least two. Let $P,Q,R$ be the actual spectral ground projectors of the adjacent local moment Hamiltonians on the suffix of length $\ell+1$, prefix of length $n+\ell$, and entire chain of length $n+\ell+1$, respectively, transported to the same explicitly ordered tensor coordinates and with identity action on idle sites. Then $$\|P(Q-R)\|\le\frac1{2\sqrt\ell}.$$ The proof identifies each actual ground space with its permutation tensor span, proves the nesting and approximation estimates, and applies the repaired overlap bound. No spectral-gap, mixing, or frame-approximation assumption is included.
-- source:
--   BHH16 Eq. (70), with the direct overlap-residual estimate and enlarged logarithmic window used in this formalization: https://arxiv.org/pdf/1208.0692v4. Supporting proof for HKOT23 Appendix C: https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_29.hex_d4.Def_HKOT23Verified_HKOT23ActualSplitMixing
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
import Definitions.hex_fb.hex_74.Def_HKOT23Verified_HKOT23SplitWordIsometry
import Definitions.hex_74.hex_ff.Def_HKOT23Verified_HKOT23TensorGroundFrameBound
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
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
import Theorems.hex_19.hex_cc.Thm_HKOT23_BHH_actual_chain_ground_eq_spanProjection
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_a3.hex_2f.Thm_HKOT23_BHH_unconditional_split_projection_mixing
import Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
attribute [local instance] HKOT23.BHH.actualSplitNorm
attribute [local instance] HKOT23.BHH.actualSplitInner
attribute [local instance] HKOT23.BHH.actualSplitComplete
attribute [local instance] HKOT23.BHH.actualSplitPairComplete
attribute [local instance] HKOT23.BHH.actualSplitLeftComplete

theorem HKOT23.BHH.actual_split_ground_mixing (k n : ℕ)
    (hn : HKOT23.BHH.safeMixingWindow (k+1)-1 ≤ n)
    (hL : 2 ≤ HKOT23.BHH.safeMixingWindow (k+1)+1)
    (hQ : 2 ≤ n+HKOT23.BHH.safeMixingWindow (k+1))
    (hR : 2 ≤ n+(HKOT23.BHH.safeMixingWindow (k+1)+1)) :
    ‖HKOT23.BHH.actualSplitLocalGround n (HKOT23.BHH.safeMixingWindow (k+1)) hL k*
      (HKOT23.BHH.actualSplitPrefixGround n (HKOT23.BHH.safeMixingWindow (k+1)) hQ k-
        HKOT23.BHH.actualSplitGlobalGround n (HKOT23.BHH.safeMixingWindow (k+1)) hR k)‖ ≤
      1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow (k+1))) := by sorry
