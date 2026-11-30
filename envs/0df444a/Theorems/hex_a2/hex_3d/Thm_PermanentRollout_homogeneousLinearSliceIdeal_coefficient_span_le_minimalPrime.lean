-- Prove2me | Theorems.hex_a2.hex_3d.Thm_PermanentRollout_homogeneousLinearSliceIdeal_coefficient_span_le_minimalPrime
-- name    : PermanentRollout.homogeneousLinearSliceIdeal_coefficient_span_le_minimalPrime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:34.673665+00:00
-- url     : https://prove2.me/theorems/a23d6828-6fd0-4d4f-95a3-56beeee6a7bb
-- title:
--   PermanentRollout.homogeneousLinearSliceIdeal_coefficient_span_le_minimalPrime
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

theorem PermanentRollout.homogeneousLinearSliceIdeal_coefficient_span_le_minimalPrime
    {t n : ℕ} (I : Ideal (MvPolynomial (Fin t) ℂ))
    (c : Fin n → Fin t → ℂ)
    (P : Ideal (MvPolynomial (Fin t) ℂ))
    (hP : P ∈ (homogeneousLinearSliceIdeal I c).minimalPrimes) :
    Submodule.span ℂ (Set.range c) ≤
      (P.restrictScalars ℂ).comap
        (permanentRolloutLinearCoordinateCombination t) := by sorry
