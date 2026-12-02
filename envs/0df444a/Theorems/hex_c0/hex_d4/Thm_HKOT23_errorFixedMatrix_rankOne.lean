-- Prove2me | Theorems.hex_c0.hex_d4.Thm_HKOT23_errorFixedMatrix_rankOne
-- name    : HKOT23.errorFixedMatrix_rankOne
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:39:47.951654+00:00
-- url     : https://prove2.me/theorems/c0d4225c-471a-597e-931c-ffc09df1be64
-- title:
--   Every fixed estimator-error matrix is a normalized rank-one matrix
-- statement:
--   Let $d,m\in\mathbb N$, let $u\in\mathbb C^d$ be unit, and let $e$ index an error-expansion term: one of $d$ diagonal identity terms, the pure-state term, or one of $md^2$ trial column-entry terms. For its fixed matrix $A_e=\mathrm{errorFixedMatrix}(u,e)$, there exist unit vectors $x,y\in\mathbb C^d$ such that
--   $$A_e=xy^*.$$
--
--   The three cases are standard diagonal matrix units, $uu^*$, and general matrix units. This supplies the rank-one structure used to bound fixed word trace coefficients.
-- source:
--   Local Lean source: `Solutions/HKOT23TraceExpansion.lean`, lines 62–77 (module `Solutions.HKOT23TraceExpansion`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23
open scoped Matrix.Norms.L2Operator

theorem HKOT23.errorFixedMatrix_rankOne {d m : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (i : HKOT23.ErrorTerm d m) :
    ∃ x y : EuclideanSpace ℂ (Fin d), ‖x‖=1 ∧ ‖y‖=1 ∧
      HKOT23.errorFixedMatrix u i=Matrix.vecMulVec x.ofLp (star y.ofLp) := by sorry
