-- Prove2me | Theorems.hex_5a.hex_83.Thm_HKOT23_BHH_safe_qubit_weighted_frame_bound
-- name    : HKOT23.BHH.safe_qubit_weighted_frame_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:19.81776+00:00
-- url     : https://prove2.me/theorems/5a839991-8176-560e-88c0-5cd179c4d29b
-- title:
--   Uniform weighted-frame control for qubits at the safe window
-- statement:
--   Let $r\ge1$, put $\ell=6\lceil\log_2(2r)\rceil$, and let $n\ge\ell-1$. Let $K$ be finite and let $Y_\pi\in M_K(\mathbb C)$, indexed by $\pi\in S_r$, satisfy $\|Y_\pi\|_{\mathrm{op}}\le C$ for a real number $C\ge0$. With $b_\pi=\operatorname{permutationVector}(2,r,\pi)^{\otimes n}$,
--   $$\left\|\sum_{\pi\in S_r}|b_\pi\rangle\langle b_\pi|\otimes Y_\pi\right\|_{\mathrm{op}}\le2C.$$
--
--   This is the qubit specialization of the weighted-frame estimate used for the overlap error.
-- source:
--   Local proved source: [Solutions/HKOT23BHHWeightedFrame.lean, lines 30–43](/home/krivi/internship/lean/Solutions/HKOT23BHHWeightedFrame.lean:30) (source module Solutions.HKOT23BHHWeightedFrame). BHH16 weighted-frame estimate specialized to qubits at the enlarged safe mixing window; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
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
import Theorems.hex_be.hex_0c.Thm_HKOT23_BHH_permutation_weighted_frame_bound
import Theorems.hex_ef.hex_d8.Thm_HKOT23_BHH_safeMixingWindow_frame_factor
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.safe_qubit_weighted_frame_bound {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n)
    {K : Type*} [Fintype K] [DecidableEq K]
    (Y : Equiv.Perm (Fin r) → Matrix K K ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hY : ∀ π,‖Y π‖ ≤ C) :
    ‖HKOT23.BHH.weightedFrameMatrix (HKOT23.BHH.permutationChainFrameMatrix 2 r n) Y‖ ≤ 2*C := by sorry
