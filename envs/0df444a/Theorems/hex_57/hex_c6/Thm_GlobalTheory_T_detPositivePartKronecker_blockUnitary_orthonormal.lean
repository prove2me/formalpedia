-- Prove2me | Theorems.hex_57.hex_c6.Thm_GlobalTheory_T_detPositivePartKronecker_blockUnitary_orthonormal
-- name    : GlobalTheory.T.detPositivePartKronecker_blockUnitary_orthonormal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:05.306411+00:00
-- url     : https://prove2.me/theorems/57c6a34d-009c-5da2-a255-66d975c1cf5d
-- title:
--   T: det Positive Part Kronecker block Unitary orthonormal
-- statement:
--   The T construction uses the det Positive Part Kronecker block Unitary orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetPositivePartKroneckerBlockUnitaryOrthonormalStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetPositivePartKroneckerBlockUnitaryOrthonormalStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetPositivePartKroneckerBlockUnitaryOrthonormal
import Mathlib
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_0f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetPositivePartKroneckerBlockUnitaryOrthonormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Datum Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.detPositivePartKronecker_blockUnitary_orthonormal : ∀ {n m : ℕ} (GS sS BS κS : Matrix (Fin n) (Fin n) ℂ) (GT sT BT κT : Matrix (Fin m) (Fin m) ℂ) (pS pT : ℕ), pS ≤ n → pT ≤ m → IsONBasis GS sS BS pS → IsONBasis GT sT BT pT → IsKMat pS κS → IsKMat pT κT → GlobalTheory.WeilParts.detPlus sS sT (BS * κS * BS⁻¹)⁻¹ (BT * κT * BT⁻¹) = detPos pT κT ^ pS * detNeg pT κT ^ (n - pS) * (detPos pS κS ^ pT)⁻¹ * (detNeg pS κS ^ (m - pT))⁻¹ := by sorry
