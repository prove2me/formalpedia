-- Prove2me | Theorems.hex_a3.hex_51.Thm_HKOT23_BHH_safe_split_projection_mixing
-- name    : HKOT23.BHH.safe_split_projection_mixing
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:41.383697+00:00
-- url     : https://prove2.me/theorems/a3519e08-7ca0-556d-9459-0564dfb291e3
-- title:
--   Safe-window mixing from explicit projection approximations
-- statement:
--   Let $r\ge1$, $\ell=6\lceil\log_2(2r)\rceil$, and $n\ge\ell-1$. On the split chain space of blocks $n,\ell,1$, formed from the one-site coefficient space indexed by pairs of length-$r$ binary words, let $P,Q,R$ be orthogonal projections with $QR=R$. Let $X,Y,Z$ be the local, prefix, and global split permutation-frame operators built from $v_\pi=\operatorname{permutationVector}(2,r,\pi)$. Suppose
--   $$\|P-X\|,\ \|Q-Y\|,\ \|R-Z\|\le\frac{r^2}{2^\ell}.$$
--   Then
--   $$\|P(Q-R)\|\le\frac1{2\sqrt\ell}.$$
--
--   This derives the mixing threshold from explicit frame approximation and nesting assumptions.
-- source:
--   Local proved source: [Solutions/HKOT23BHHSplitFrameMixing.lean, lines 125–154](/home/krivi/internship/lean/Solutions/HKOT23BHHSplitFrameMixing.lean:125) (source module Solutions.HKOT23BHHSplitFrameMixing). BHH16 Eq. (70), derived from explicit frame approximation and nesting hypotheses with the enlarged safe window; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3d.hex_4d.Thm_HKOT23_BHH_projection_product_replacement
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_0d.hex_ce.Thm_HKOT23_BHH_safe_split_frame_product_budget
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete

theorem HKOT23.BHH.safe_split_projection_mixing {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n)
    (P Q R : HKOT23.BHH.SplitChainSpace ((Fin r → Fin 2) × (Fin r → Fin 2)) n (HKOT23.BHH.safeMixingWindow r) →L[ℂ]
      HKOT23.BHH.SplitChainSpace ((Fin r → Fin 2) × (Fin r → Fin 2)) n (HKOT23.BHH.safeMixingWindow r))
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hQR : Q*R=R)
    (hPX : ‖P-HKOT23.BHH.splitLocalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)‖ ≤
      (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r)
    (hQY : ‖Q-HKOT23.BHH.splitPrefixFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)‖ ≤
      (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r)
    (hRZ : ‖R-HKOT23.BHH.splitGlobalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)‖ ≤
      (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r) :
    ‖P*(Q-R)‖ ≤ 1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by sorry
