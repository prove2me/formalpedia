-- Prove2me | Theorems.hex_5c.hex_df.Thm_PermanentRollout_homogeneousIdeal_exists_independent_linear_origin_slices
-- name    : PermanentRollout.homogeneousIdeal_exists_independent_linear_origin_slices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:34.673665+00:00
-- url     : https://prove2.me/theorems/5cdf5bf5-5500-41b8-846e-cb20fb33094d
-- title:
--   PermanentRollout.homogeneousIdeal_exists_independent_linear_origin_slices
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.homogeneousIdeal_exists_independent_linear_origin_slices
    {t n : ℕ} (I : Ideal (MvPolynomial (Fin t) ℂ))
    (hI : I.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin t) ℂ))
    (hproper : I ≠ ⊤) (hlength : n ≤ t)
    (hdimension : ringKrullDim (MvPolynomial (Fin t) ℂ ⧸ I) ≤
      (↑n : WithBot ℕ∞)) :
    ∃ c : Fin n → Fin t → ℂ,
      LinearIndependent ℂ c ∧
        MvPolynomial.zeroLocus ℂ (homogeneousLinearSliceIdeal I c) =
          ({0} : Set (Fin t → ℂ)) := by sorry
