-- Prove2me | Theorems.hex_a3.hex_2f.Thm_HKOT23_BHH_unconditional_split_projection_mixing
-- name    : HKOT23.BHH.unconditional_split_projection_mixing
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:14:50.595873+00:00
-- url     : https://prove2.me/theorems/a32f0927-223c-5e7b-8942-6e633e57bae8
-- title:
--   The overlapping permutation-span projections meet the martingale mixing threshold
-- statement:
--   Let $r\ge1$, let $\ell=6\lceil\log_2(2r)\rceil$, and let $n\ge\ell-1$. Split the chain coefficient space into consecutive blocks of lengths $n,\ell,1$. Let $P$ project onto the permutation tensor span on the last $\ell+1$ sites, with the first block idle; let $Q$ be the corresponding projection on the first $n+\ell$ sites, with the last site idle; and let $R$ be the projection onto the global permutation tensor span. Then $$\|P(Q-R)\|\le\frac1{2\sqrt\ell}.$$ These are concretely defined orthogonal projections. Their nesting and all three frame-approximation bounds are proved, rather than supplied as hypotheses. The estimate uses the valid direct overlap bound at the larger logarithmic window.
-- source:
--   BHH16 Eq. (70), with the direct overlap-residual estimate and enlarged logarithmic window used in this formalization: https://arxiv.org/pdf/1208.0692v4. Supporting proof for HKOT23 Appendix C: https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
import Definitions.hex_07.hex_f6.Def_HKOT23Verified_HKOT23SplitProjectionErrors
import Definitions.hex_fb.hex_74.Def_HKOT23Verified_HKOT23SplitWordIsometry
import Definitions.hex_9b.hex_3e.Def_HKOT23Verified_HKOT23UnconditionalSplitMixing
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
import Theorems.hex_ce.hex_ab.Thm_HKOT23_BHH_euclidean_frame_support_eq_spanProjection
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
import Theorems.hex_82.hex_7e.Thm_HKOT23_BHH_frame_operator_support_bound
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_a3.hex_51.Thm_HKOT23_BHH_safe_split_projection_mixing
import Theorems.hex_73.hex_b3.Thm_HKOT23_BHH_splitPrefixProjection_nested
import Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
attribute [local instance] HKOT23.BHH.unconditionalSplitNorm
attribute [local instance] HKOT23.BHH.unconditionalSplitInner

theorem HKOT23.BHH.unconditional_split_projection_mixing {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n) :
    ‖HKOT23.BHH.splitLocalProjection (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)*
      (HKOT23.BHH.splitPrefixProjection (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)-
        HKOT23.BHH.splitGlobalProjection (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r))‖ ≤
      1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by sorry
