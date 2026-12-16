-- Prove2me | Theorems.hex_97.hex_40.Thm_SqrtColumns_posSemidef_eq_sum_columns
-- name    : SqrtColumns.posSemidef_eq_sum_columns
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:38:19.160331+00:00
-- url     : https://prove2.me/theorems/9740f1ac-18b1-566c-91f2-5071c60c158f
-- title:
--   The columns of the square root decompose a positive semidefinite matrix
-- statement:
--   Let $\rho$ be a positive semidefinite complex matrix indexed by a finite type $n$, and let
--   $\sqrt{\rho}$ denote its positive semidefinite square root. Then $\rho$ is the sum of the rank-one
--   matrices built from the *columns* of $\sqrt{\rho}$:
--   $$ \rho \;=\; \sum_{k} |\psi_k\rangle\langle\psi_k|, \qquad (\psi_k)_p = (\sqrt{\rho})_{p,k}. $$
--   Equivalently, $\rho_{pq}=\sum_k (\sqrt{\rho})_{pk}\,\overline{(\sqrt{\rho})_{qk}}$, which is the
--   entrywise form of $\rho=\sqrt{\rho}\,\sqrt{\rho}^{\dagger}$.
--
--   The decomposition is explicit: no eigenvalue decomposition is required, and the terms are
--   unnormalized.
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

/-- The columns of the positive semidefinite square root decompose a positive
semidefinite matrix into rank-one (unnormalized pure) terms. -/
theorem posSemidef_eq_sum_columns {n : Type*} [Fintype n] [DecidableEq n]
    (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    rho = ∑ k : n, (Matrix.of fun p q =>
      (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) q k) : Matrix n n ℂ) := by
  sorry

end SqrtColumns
