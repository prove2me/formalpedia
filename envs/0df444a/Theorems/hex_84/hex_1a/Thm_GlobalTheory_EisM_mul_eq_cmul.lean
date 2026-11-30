-- Prove2me | Theorems.hex_84.hex_1a.Thm_GlobalTheory_EisM_mul_eq_cmul
-- name    : GlobalTheory.EisM.mul_eq_cmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:03.984106+00:00
-- url     : https://prove2.me/theorems/841abc6d-7916-5cfc-87d1-965f6ab7cd19
-- title:
--   Eis M: mul eq cmul
-- statement:
--   The Eis M construction uses the mul eq cmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/PetIPSmulRight.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/PetIPSmulRight.lean#L55-L57

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup
open scoped MatrixGroups Real ComplexConjugate
open GlobalTheory GlobalTheory.EisM
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.EisM.mul_eq_cmul (f g : ℕ → K) : mul f g = GlobalTheory.KummerEisensteinGalois.cmul f g := by sorry
