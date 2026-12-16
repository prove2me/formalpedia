-- Prove2me | Theorems.hex_b1.hex_27.Thm_SqrtColumns_sum_sq_columns
-- name    : SqrtColumns.sum_sq_columns
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:39:42.976317+00:00
-- url     : https://prove2.me/theorems/b1276d4f-2826-50d0-bee5-ea9f8cf7e682
-- title:
--   The squared column norms of the square root sum to the trace
-- statement:
--   Let $\rho$ be a positive semidefinite complex matrix indexed by a finite type $n$. The squared
--   Euclidean norms of the columns of $\sqrt{\rho}$ sum to the trace of $\rho$:
--   $$ \sum_{k}\sum_{p} \bigl|(\sqrt{\rho})_{pk}\bigr|^{2} \;=\; \mathrm{Re}\,\mathrm{Tr}\,\rho . $$
--   This is $\mathrm{Tr}(\sqrt{\rho}\,\sqrt{\rho}^{\dagger})=\mathrm{Tr}\,\rho$ written out entrywise.
--   In particular, if $\rho$ is a density matrix the column weights sum to one.
-- source:
--   Extracted from the proof of QAlgorithms.Papers.Independent.Intake100.P57.choi_diamond_bound, where it replaces the spectral theorem. Related but distinct: Matrix.PosSemidef.exists_eq_sum_vecMulVec on this platform is over the reals and is an existence statement; this is over the complex field, gives the decomposition explicitly as the columns of CFC.sqrt, and is paired with a companion identifying the weights.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_b7.hex_81.Def_QAlgorithms_Papers_Independent_Information100_P34

set_option autoImplicit false

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open scoped Matrix ComplexConjugate Kronecker ComplexOrder MatrixOrder NNReal

noncomputable section

namespace SqrtColumns

/-- The squared column norms of the positive semidefinite square root sum to the trace. -/
theorem sum_sq_columns {n : Type*} [Fintype n] [DecidableEq n]
    (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (∑ k : n, ∑ p : n, ‖(CFC.sqrt rho) p k‖ ^ 2) = rho.trace.re := by
  sorry

end SqrtColumns
