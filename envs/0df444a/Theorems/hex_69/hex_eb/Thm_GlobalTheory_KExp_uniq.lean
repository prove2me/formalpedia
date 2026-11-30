-- Prove2me | Theorems.hex_69.hex_eb.Thm_GlobalTheory_KExp_uniq
-- name    : GlobalTheory.KExp.uniq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:48:01.383735+00:00
-- url     : https://prove2.me/theorems/69eb1323-587f-5c32-9e7c-d6984c1971fa
-- title:
--   KExp: uniq
-- statement:
--   The KExp construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitQExpansionCoefficients.lean#L18-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitQExpansionCoefficients.lean#L18-L103

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Definitions.hex_a2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegralStatement
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
open GlobalTheory GlobalTheory.KExp

theorem GlobalTheory.KExp.uniq (d : ℚ → ℂ) (hwf : (Function.support d).IsWF) (S : Set ℂ)
    (hz : ∀ z ∈ S, HasSum (fun r : ℚ => d r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z)) 0)
    (z1 : ℂ) (h1 : Summable (fun r : ℚ => d r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z1)))
    (hS : ∀ y : ℝ, ∃ z ∈ S, y < z.im) : d = 0 := by sorry
