-- Prove2me | Theorems.hex_65.hex_5e.Thm_HKOT23_fixed_word_trace_norm_le_one
-- name    : HKOT23.fixed_word_trace_norm_le_one
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:04.889868+00:00
-- url     : https://prove2.me/theorems/655ee67b-5af5-5c4d-91c4-7422ad64b27f
-- title:
--   Every positive-length fixed trace word has modulus at most one
-- statement:
--   Let $d\ge1$ and $m,k\in\mathbb N$, and let $u\in\mathbb C^d$ be a unit vector. The finite label set $\operatorname{ErrorTerm}(d,m)$ consists of $d$ diagonal-unit labels, one pure-state label, and labels $(t,a,b)$ with $t<m$ and $a,b<d$. Let their fixed matrices be $F_i=E_{ii}$, $F_*=uu^*$, and $F_{(t,a,b)}=E_{ab}$. For every ordered word $w$ of length $k+1$ in this label set,
--   $$\left|\operatorname{tr}\bigl(F_{w_0}F_{w_1}\cdots F_{w_k}\bigr)\right|\le1.$$
--
--   This bounds the fixed trace coefficient in each positive-length term of the estimator-error expansion.
-- source:
--   Local proved source: [Solutions/HKOT23TraceExpansion.lean, lines 84–107](/home/krivi/internship/lean/Solutions/HKOT23TraceExpansion.lean:84) (source module Solutions.HKOT23TraceExpansion). HKOT23 Appendix C, the fixed trace coefficient in the ordered expansion preceding Eq. (104); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_84.hex_14.Def_HKOT23Verified_Def_HKOT23_TraceExpansion
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_c0.hex_d4.Thm_HKOT23_errorFixedMatrix_rankOne
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23
open scoped Matrix.Norms.L2Operator

theorem HKOT23.fixed_word_trace_norm_le_one {d m k : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (word : Fin (k+1) → HKOT23.ErrorTerm d m) :
    ‖Matrix.trace ((List.ofFn (fun q => HKOT23.errorFixedMatrix u (word q))).prod)‖ ≤ 1 := by sorry
