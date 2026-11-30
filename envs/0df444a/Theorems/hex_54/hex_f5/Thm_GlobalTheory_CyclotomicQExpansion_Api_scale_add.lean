-- Prove2me | Theorems.hex_54.hex_f5.Thm_GlobalTheory_CyclotomicQExpansion_Api_scale_add
-- name    : GlobalTheory.CyclotomicQExpansion.Api.scale_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:16.410787+00:00
-- url     : https://prove2.me/theorems/54f504d4-66ee-483c-9732-a69670b150de
-- title:
--   Api: scale add
-- statement:
--   The Api construction uses the scale add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L59-L62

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
variable {R : Type*} [CommRing R]
open GlobalTheory.CyclotomicQExpansion.Api

theorem GlobalTheory.CyclotomicQExpansion.Api.scale_add (a : ℚ) (φ ψ : HahnSeries ℚ R) : scale a (φ + ψ) = scale a φ + scale a ψ := by sorry
