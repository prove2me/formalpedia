-- Prove2me | Theorems.hex_aa.hex_15.Thm_DiamondNorm_idTensorSuperop_krausApply
-- name    : DiamondNorm.idTensorSuperop_krausApply
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:11:20.553238+00:00
-- url     : https://prove2.me/theorems/aa158eb4-2881-5400-80f4-a5a3659407cb
-- title:
--   The identity tensored with a Kraus map is a Kraus map
-- statement:
--   Tensoring with the identity on a reference register turns a Kraus family into a Kraus family: if
--   $\Phi(\rho) = \sum_k E_k \rho E_k^{\dagger}$, then for every operator $X$ on the joint register,
--   $$ (\mathrm{id}_R \otimes \Phi)(X) = \sum_k (I_R \otimes E_k)\, X \,(I_R \otimes E_k)^{\dagger}. $$
--   Both sides are stated for the fixed product basis, and no positivity or normalisation of $X$ is
--   assumed.
-- source:
--   Derived statements, proved here, about the input-stabilized rectangular diamond norm of arXiv:2609.30762v1, PDF pp.4-5 as frozen in this intake. The defining supremum is over a set that must be shown bounded before anything can be derived from a diamond-norm hypothesis; these statements establish that for a difference of completely positive maps and record the resulting comparison.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_64.hex_d8.Def_QAlgorithms_Papers_Independent_Information100_P69

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius

noncomputable section

namespace DiamondNorm

theorem idTensorSuperop_krausApply {R iota kappa K : Type*} [Fintype R] [DecidableEq R]
    [Fintype iota] [Fintype kappa] [Fintype K] (E : K → Matrix kappa iota ℂ)
    (X : Matrix (R × iota) (R × iota) ℂ) :
    idTensorSuperop (krausApply E) X
      = ∑ k, ((1 : Matrix R R ℂ) ⊗ₖ E k) * X * (((1 : Matrix R R ℂ) ⊗ₖ E k))ᴴ := by
  sorry

end DiamondNorm
