-- Prove2me | Theorems.hex_88.hex_7b.Thm_HKOT23_GKKT_normalized_leading_projector_trace_error
-- name    : HKOT23.GKKT.normalized_leading_projector_trace_error
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:45.781477+00:00
-- url     : https://prove2.me/theorems/887ba787-8753-5749-8ce4-11922676b88c
-- title:
--   The normalized leading eigenprojector approximates a pure state
-- statement:
--   Let $\sigma\in M_d(\mathbb C)$ be positive semidefinite with trace one. Choose a spectral index $i$ whose eigenvalue satisfies $\lambda_i\le1$ and $\lambda_i=\|\sigma\|_{\mathrm{op}}$, and let $P_i=q_iq_i^*$ be the rank-one projector onto the corresponding normalized eigenvector. If $u\in\mathbb C^d$ is a unit vector and $\|\sigma-uu^*\|_1\le\delta$ for $\delta\in\mathbb R$, then
--   $$\|P_i-uu^*\|_1\le3\delta.$$
--
--   This validates normalized rank-one postprocessing of a positive trace-one estimate.
-- source:
--   Local proved source: [Solutions/HKOT23NormalizedRankOne.lean, lines 18–60](/home/krivi/internship/lean/Solutions/HKOT23NormalizedRankOne.lean:18) (source module Solutions.HKOT23NormalizedRankOne). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_d6.Thm_HKOT23_GKKT_leading_eigenvalue_tail_le_trace_error
import Theorems.hex_40.hex_92.Thm_HKOT23_GKKT_spectral_truncation_tail_traceNorm
import Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.normalized_leading_projector_trace_error {d : ℕ}
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (htrace : σ.trace=1)
    (i : Fin d) (hi1 : hσ.isHermitian.eigenvalues i ≤ 1)
    (hnorm : ‖σ‖=hσ.isHermitian.eigenvalues i)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (delta : ℝ)
    (hclose : WildeQIT.traceNorm (σ-Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ delta) :
    WildeQIT.traceNorm (HKOT23.columnProjector hσ.isHermitian.eigenvectorUnitary.val i-
      Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ 3*delta := by sorry
