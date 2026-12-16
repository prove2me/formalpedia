-- Prove2me | Theorems.hex_60.hex_2e.Thm_TraceNormSeminorm_traceNorm_sum_le
-- name    : TraceNormSeminorm.traceNorm_sum_le
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:37:59.821667+00:00
-- url     : https://prove2.me/theorems/602e23d8-633c-5716-abf2-edae2cb6ba12
-- title:
--   Iterated triangle inequality for the trace norm
-- statement:
--   The trace norm $\|X\|_1=\mathrm{Re}\,\mathrm{Tr}\sqrt{X^{\dagger}X}$ satisfies the triangle
--   inequality for an arbitrary finite sum: for any finite index set $s$ and any family of square
--   complex matrices $f_k$,
--   $$ \Bigl\|\sum_{k\in s} f_k\Bigr\|_1 \;\leq\; \sum_{k\in s}\|f_k\|_1 . $$
--   The index type of the matrices may live in any universe.
-- source:
--   Extracted from the proof of QAlgorithms.Papers.Independent.Intake100.P57.choi_diamond_bound, proved from the accepted BenyOreshkov.AQEC.traceNorm_dual. Mathlib carries no Schatten-1, nuclear or trace-class norm on matrices (only the L2 operator and Frobenius norms), so there is no normed structure to inherit this from, and a direct proof would need polar decomposition or an SVD factorisation, neither of which Mathlib has. BosonicLearn.traceDist_triangle is the binary case for a different quantity.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

noncomputable section

namespace TraceNormSeminorm

/-- Iterated triangle inequality for the trace norm. -/
theorem traceNorm_sum_le {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    (s : Finset K) (f : K → Matrix n n ℂ) :
    QAlgorithms.traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, QAlgorithms.traceNorm (f k) := by
  sorry

end TraceNormSeminorm
