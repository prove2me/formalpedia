-- Prove2me | Theorems.hex_aa.hex_f8.Thm_GlobalTheory_T_exists_addHom_zmod_prime_pow_one_of_not_isUnit
-- name    : GlobalTheory.T.exists_addHom_zmod_prime_pow_one_of_not_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:18:08.045212+00:00
-- url     : https://prove2.me/theorems/aaf85ffc-34d4-5e09-98f9-ed976ee033c8
-- title:
--   T: exists add Hom zmod prime pow one of not is Unit
-- statement:
--   The T construction uses the exists add Hom zmod prime pow one of not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnit
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_04.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_addHom_zmod_prime_pow_one_of_not_isUnit : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (l m : ℕ), l.Prime → ¬ IsUnit (l : R) → ∃ φ : R →+ ZMod (l ^ m), φ 1 = 1 ∧ ∀ x, φ ((l : R) ^ m * x) = 0 := by sorry
