-- Prove2me | Theorems.hex_60.hex_21.Thm_HKOT23_GKKT_abs_pure_trace_pairing_le
-- name    : HKOT23.GKKT.abs_pure_trace_pairing_le
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:21.344378+00:00
-- url     : https://prove2.me/theorems/6021041d-5e7b-5200-ac49-a3c2f56b918a
-- title:
--   Absolute Hermitian quadratic pairing is bounded by the matrix absolute value
-- statement:
--   Let $d\in\mathbb N$, let $v\in\mathbb C^d$, and let $A\in\mathbb C^{d\times d}$ be Hermitian. Write $|A|$ for the matrix absolute value defined by continuous functional calculus. Then
--   $$\bigl|\operatorname{Re}\operatorname{tr}(vv^*A)\bigr|\le\operatorname{Re}\operatorname{tr}(vv^*|A|).$$
--
--   No normalization of $v$ is assumed. This replaces signed pure-state pairings by positive pairings in the scalar moment analysis.
-- source:
--   Local Lean source: `Solutions/HKOT23AbsoluteQuadratic.lean`, lines 15–30 (module `Solutions.HKOT23AbsoluteQuadratic`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.abs_pure_trace_pairing_le {d : ℕ} (v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    |(Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*A)).re| ≤
      (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*CFC.abs A)).re := by sorry
