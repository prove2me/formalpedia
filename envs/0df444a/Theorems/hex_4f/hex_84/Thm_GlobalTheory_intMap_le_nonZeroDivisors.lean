-- Prove2me | Theorems.hex_4f.hex_84.Thm_GlobalTheory_intMap_le_nonZeroDivisors
-- name    : GlobalTheory.intMap_le_nonZeroDivisors
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T22:57:00.594874+00:00
-- url     : https://prove2.me/theorems/4f848b4e-f4b7-4d0d-99e4-d897bc2e9e41
-- title:
--   Global Theory: int Map le non Zero Divisors
-- statement:
--   The Global Theory construction uses the int Map le non Zero Divisors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMaxPrincipleWeightedFiniteTypeInt.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMaxPrincipleWeightedFiniteTypeInt.lean#L13-L17

import Mathlib
import Definitions.hex_2f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMaximumPrincipleWeightFiniteMvPolynomialStatement
import Definitions.hex_d4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMaxPrincipleWeightedFiniteTypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.intMap_le_nonZeroDivisors (B : Type) [CommRing B] [IsDomain B] [CharZero B] :
    Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ) ≤ nonZeroDivisors B := by sorry
