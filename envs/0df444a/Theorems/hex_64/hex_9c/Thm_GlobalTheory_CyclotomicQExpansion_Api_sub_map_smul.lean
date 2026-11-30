-- Prove2me | Theorems.hex_64.hex_9c.Thm_GlobalTheory_CyclotomicQExpansion_Api_sub_map_smul
-- name    : GlobalTheory.CyclotomicQExpansion.Api.sub_map_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:38:01.948276+00:00
-- url     : https://prove2.me/theorems/649c56a0-3f9d-4f0d-b6bb-6d6a4f2adcf6
-- title:
--   Api: sub map smul
-- statement:
--   The Api construction uses the sub map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L125-L126

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
omit [Algebra ℚ Ω]

theorem GlobalTheory.CyclotomicQExpansion.Api.sub_map_smul (a b d : ℚ) (t : Ω) (φ : HahnSeries ℚ Ω) : sub ε a b d (t • φ) = t • sub ε a b d φ := by sorry
