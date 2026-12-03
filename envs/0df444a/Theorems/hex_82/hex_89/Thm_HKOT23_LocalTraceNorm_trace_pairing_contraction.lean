-- Prove2me | Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
-- name    : HKOT23.LocalTraceNorm.trace_pairing_contraction
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:34.182157+00:00
-- url     : https://prove2.me/theorems/82893fce-e7c9-53aa-978b-69b268ee301a
-- title:
--   A contraction bounds the trace pairing by trace norm
-- statement:
--   Let $I$ be a finite set and let $X,S\in M_I(\mathbb C)$. If $\|S\|_{\mathrm{op}}\le1$, then
--   $$|\operatorname{tr}(XS)|\le\|X\|_1.$$
--   The absolute value is the complex modulus and $\|X\|_1$ is the matrix trace norm; no Hermitian hypothesis is required.
--
--   This is the trace-pairing contraction estimate used to compare state errors and scalar observables.
-- source:
--   Local proved source: [Solutions/HKOT23LocalTraceBounds.lean, lines 76–103](/home/krivi/internship/lean/Solutions/HKOT23LocalTraceBounds.lean:76) (source module Solutions.HKOT23LocalTraceBounds). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_2d.hex_74.Thm_HKOT23_LocalTraceNorm_trace_in_eigenbasis
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm

theorem HKOT23.LocalTraceNorm.trace_pairing_contraction {I : Type} [Fintype I] [DecidableEq I]
    (X S : Matrix I I ℂ) (hS : ‖S‖ ≤ 1) :
    ‖(X*S).trace‖ ≤ WildeQIT.traceNorm X := by sorry
