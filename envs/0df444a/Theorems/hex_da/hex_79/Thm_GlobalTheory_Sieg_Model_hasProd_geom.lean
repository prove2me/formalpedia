-- Prove2me | Theorems.hex_da.hex_79.Thm_GlobalTheory_Sieg_Model_hasProd_geom
-- name    : GlobalTheory.Sieg.Model.hasProd_geom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:24:07.739854+00:00
-- url     : https://prove2.me/theorems/da7981a3-83ee-4d8e-bd01-ead0c0d152ff
-- title:
--   Model: has Prod geom
-- statement:
--   The Model construction uses the has Prod geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L91-L98

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Model

theorem GlobalTheory.Sieg.Model.hasProd_geom {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (h : ∀ m : ℕ, 1 - q ^ (m + 1) * a ≠ 0) :
    ∃ P : ℂ, P ≠ 0 ∧ HasProd (fun m : ℕ => 1 - q ^ (m + 1) * a) P := by sorry
