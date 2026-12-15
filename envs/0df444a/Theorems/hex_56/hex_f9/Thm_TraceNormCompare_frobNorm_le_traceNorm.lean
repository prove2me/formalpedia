-- Prove2me | Theorems.hex_56.hex_f9.Thm_TraceNormCompare_frobNorm_le_traceNorm
-- name    : TraceNormCompare.frobNorm_le_traceNorm
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:11:23.446682+00:00
-- url     : https://prove2.me/theorems/56f9f4f2-bb0d-597e-aeae-d8611d221362
-- title:
--   The Frobenius norm is at most the trace norm
-- statement:
--   The Frobenius norm of a square complex matrix is at most its trace norm:
--   $$ \|M\|_F \leq \|M\|_1 . $$
--   Equivalently, $\sqrt{\sum_i \sigma_i^2} \leq \sum_i \sigma_i$ for the singular values $\sigma_i$.
-- source:
--   Derived statements, proved here. Basic comparison inequalities between the trace norm and the Frobenius norm of the QAlgorithms definitions, both expressed through the eigenvalues of M-dagger M. Submitted as the elementary bricks a trace-norm argument needs before the triangle inequality (which requires polar decomposition) is available.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances

open QAlgorithms

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius

noncomputable section

namespace TraceNormCompare

theorem frobNorm_le_traceNorm {iota : Type*} [Fintype iota] [DecidableEq iota]
    (M : Matrix iota iota ℂ) :
    frobNorm M ≤ traceNorm M := by
  sorry

end TraceNormCompare
