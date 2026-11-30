-- Prove2me | Theorems.hex_b7.hex_95.Thm_PermanentFormulaLowerBound_matchingPolynomial_natDegree_le
-- name    : PermanentFormulaLowerBound.matchingPolynomial_natDegree_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:42.612018+00:00
-- url     : https://prove2.me/theorems/b79525e0-4a71-4ea6-a3ba-6de465f892d4
-- title:
--   PermanentFormulaLowerBound.matchingPolynomial_natDegree_le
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

theorem PermanentFormulaLowerBound.matchingPolynomial_natDegree_le {F : Type*} [CommRing F] [Nontrivial F]
    {ell m : ℕ} (p : Fin m → F) (P : Finset (Fin ell)) :
    (matchingPolynomial p P).natDegree ≤ matchingBinaryDegree P := by sorry
