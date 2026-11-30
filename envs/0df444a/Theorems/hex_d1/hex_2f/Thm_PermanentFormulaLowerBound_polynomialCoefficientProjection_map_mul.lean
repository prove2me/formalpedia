-- Prove2me | Theorems.hex_d1.hex_2f.Thm_PermanentFormulaLowerBound_polynomialCoefficientProjection_map_mul
-- name    : PermanentFormulaLowerBound.polynomialCoefficientProjection_map_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:41.96597+00:00
-- url     : https://prove2.me/theorems/d12fea1d-12ac-4bc1-818a-6f3ca61cc184
-- title:
--   PermanentFormulaLowerBound.polynomialCoefficientProjection_map_mul
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentFormulaLowerBound
universe u v w
open scoped BigOperators Kronecker Matrix IntermediateField.algebraAdjoinAdjoin
noncomputable section
variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

theorem PermanentFormulaLowerBound.polynomialCoefficientProjection_map_mul
    (φ : E →ₗ[K] K) (q : MvPolynomial ι K) (f : MvPolynomial ι E) :
    polynomialCoefficientProjection φ
        (MvPolynomial.map (algebraMap K E) q * f) =
      q * polynomialCoefficientProjection φ f := by sorry
