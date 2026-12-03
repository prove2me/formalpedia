-- Prove2me | Theorems.hex_8e.hex_25.Thm_HKOT23_source_reconstruction_map
-- name    : HKOT23.source_reconstruction_map
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:34.727274+00:00
-- url     : https://prove2.me/theorems/8e25f36e-5029-537a-a1cd-95b9d94fded9
-- title:
--   A reconstruction map with a uniform pure-state overlap guarantee
-- statement:
--   For every $d\ge1$, there exists a map $R:\mathbb C^{d\times d}\to\mathbb C^d$ such that whenever $L$ is Hermitian with trace one,
--   $$\|R(L)\|=1,$$
--   and, for every unit vector $u\in\mathbb C^d$ and real $\eta$,
--   $$\|L-uu^*\|_{\rm op}\le\eta\quad\Longrightarrow\quad1-72\eta^2\le|\langle u,R(L)\rangle|.$$
--
--   The same map serves all such $L$, $u$, and $\eta$. This packages the analytic projected least-squares choice into the reconstruction map used by the tomography probability theorem.
-- source:
--   Local Lean source: `Solutions/HKOT23SourceAnalyticTomography.lean`, lines 11–32 (module `Solutions.HKOT23SourceAnalyticTomography`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_a4.hex_09.Def_HKOT23Verified_Def_HKOT23_ProjectedLS
import Definitions.hex_e2.hex_d0.Def_HKOT23Verified_HKOT23ProjectedLS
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_44.hex_5a.Thm_HKOT23_GKKT_pls_pure_reconstruction_exists
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.source_reconstruction_map {d : ℕ} (hd : 0 < d) :
    ∃ reconstruct : Matrix (Fin d) (Fin d) ℂ → EuclideanSpace ℂ (Fin d),
      ∀ L : Matrix (Fin d) (Fin d) ℂ, L.IsHermitian → L.trace=1 →
        ‖reconstruct L‖=1 ∧
        ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖=1 → ∀ eta : ℝ,
          ‖L-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ eta →
          1-72*eta^2 ≤ ‖inner ℂ u (reconstruct L)‖ := by sorry
