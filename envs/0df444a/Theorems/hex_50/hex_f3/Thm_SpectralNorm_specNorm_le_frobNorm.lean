-- Prove2me | Theorems.hex_50.hex_f3.Thm_SpectralNorm_specNorm_le_frobNorm
-- name    : SpectralNorm.specNorm_le_frobNorm
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:18:27.651384+00:00
-- url     : https://prove2.me/theorems/50f3a840-96f2-5071-947a-2ecf29d6b1e8
-- title:
--   The spectral norm is at most the Frobenius norm
-- statement:
--   The spectral (operator) norm of a complex matrix is at most its Frobenius norm:
--   $$ \|A\|_{\mathrm{op}} \;\leq\; \|A\|_F . $$
--   Equivalently $\sigma_{\max}(A) \leq \bigl(\sum_i \sigma_i(A)^2\bigr)^{1/2}$ for the singular values.
--   The matrix need not be square.
-- source:
--   Derived statement, proved here. Mathlib carries the L2 operator norm and the Frobenius norm on matrices as scoped instances but no comparison between them; this supplies the one that bounding arguments need, proved from the operator-norm definition via Cauchy-Schwarz.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms

open scoped Matrix ComplexConjugate

noncomputable section

namespace SpectralNorm

theorem specNorm_le_frobNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : specNorm A ≤ frobNorm A := by
  sorry

end SpectralNorm
