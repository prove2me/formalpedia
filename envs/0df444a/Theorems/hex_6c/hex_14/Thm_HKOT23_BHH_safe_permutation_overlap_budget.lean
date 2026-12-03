-- Prove2me | Theorems.hex_6c.hex_14.Thm_HKOT23_BHH_safe_permutation_overlap_budget
-- name    : HKOT23.BHH.safe_permutation_overlap_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:22.392393+00:00
-- url     : https://prove2.me/theorems/6c149585-1cf4-5e40-af83-04e9fe35bb5d
-- title:
--   Safe-window budget for the actual permutation overlap residual
-- statement:
--   Let $r\ge1$, let $v_\pi=2^{-r/2}\operatorname{vec}(P_\pi)$ be the normalized permutation vectors in local dimension $2$, and put $\ell=6\,\operatorname{clog}_2(2r)$. For every $i\in S_r$, the actual tensor overlap residual $R_i^{(\ell)}=\mathrm{overlapResidual}(v,\ell,i)$ obeys
--   $$2\|R_i^{(\ell)}\|_{\rm op}+\frac{5r^2}{2^\ell}\le\frac{1}{2\sqrt\ell}.$$
--
--   The residual is the sum of overlap-weighted rank-one tensor factors with final factor $|v_j\rangle\langle v_j|(I-|v_i\rangle\langle v_i|)$ over $j\ne i$. This combines its valid $\ell$-power overlap estimate with the five projection-replacement errors.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHSafeOverlap.lean`, lines 32–54 (module `Solutions.HKOT23BHHSafeOverlap`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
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
import Theorems.hex_a4.hex_95.Thm_HKOT23_BHH_permutation_overlapResidual_norm_le
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_b1.hex_d9.Thm_HKOT23_BHH_safe_window_mixing_threshold
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.safe_permutation_overlap_budget {r : ℕ} (hr : 0 < r)
    (i : Equiv.Perm (Fin r)) :
    2*‖HKOT23.BHH.overlapResidual (HKOT23.BHH.permutationVector 2 r) (HKOT23.BHH.safeMixingWindow r) i‖+
      5*(r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r ≤
        1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by sorry
