-- Prove2me | Theorems.hex_71.hex_6f.Thm_GlobalTheory_CyclotomicQExpansion_Api_ent_div_pos
-- name    : GlobalTheory.CyclotomicQExpansion.Api.ent_div_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:59.086863+00:00
-- url     : https://prove2.me/theorems/716fd3ab-ef50-519b-ac4c-75fbf294750c
-- title:
--   Api: ent div pos
-- statement:
--   The Api construction uses the ent div pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L128-L133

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

theorem GlobalTheory.CyclotomicQExpansion.Api.ent_div_pos (g : GQ) (hg : ent g 1 0 = 0) : 0 < ent g 0 0 / ent g 1 1 := by sorry
