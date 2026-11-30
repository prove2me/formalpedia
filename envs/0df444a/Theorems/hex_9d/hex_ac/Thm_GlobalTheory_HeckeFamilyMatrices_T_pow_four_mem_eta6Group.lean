-- Prove2me | Theorems.hex_9d.hex_ac.Thm_GlobalTheory_HeckeFamilyMatrices_T_pow_four_mem_eta6Group
-- name    : GlobalTheory.HeckeFamilyMatrices.T_pow_four_mem_eta6Group
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:13:29.38331+00:00
-- url     : https://prove2.me/theorems/9dac167d-0ea6-599e-bf4f-038a0c56602f
-- title:
--   Hecke Family Matrices: T pow four mem eta6 Group
-- statement:
--   The Hecke Family Matrices construction uses the T pow four mem eta6 Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EtaSixProductDifferentiable.lean#L145-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EtaSixProductDifferentiable.lean#L145-L146

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane
open scoped MatrixGroups ModularForm
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
open Complex Function ModularForm
open scoped Manifold Real

theorem GlobalTheory.HeckeFamilyMatrices.T_pow_four_mem_eta6Group : ModularGroup.T ^ 4 ∈ eta6Group := by sorry
