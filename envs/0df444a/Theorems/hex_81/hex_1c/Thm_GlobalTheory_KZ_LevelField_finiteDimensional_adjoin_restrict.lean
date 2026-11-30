-- Prove2me | Theorems.hex_81.hex_1c.Thm_GlobalTheory_KZ_LevelField_finiteDimensional_adjoin_restrict
-- name    : GlobalTheory.KZ.LevelField.finiteDimensional_adjoin_restrict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:34:15.672732+00:00
-- url     : https://prove2.me/theorems/811cc4ed-ecfd-5dce-a358-4648c4d41f83
-- title:
--   Level Field: finite Dimensional adjoin restrict
-- statement:
--   The Level Field construction uses the finite Dimensional adjoin restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelFunctionsIntermediateField.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelFunctionsIntermediateField.lean#L13-L40

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Definitions.hex_53.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GammaLeKer
import Definitions.hex_9d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelFunctionsIntermediateField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelField

theorem GlobalTheory.KZ.LevelField.finiteDimensional_adjoin_restrict {F K : Type} [Field F] [Field K] [Algebra F K] (α : K)
    (L : IntermediateField (IntermediateField.adjoin F {α}) K)
    (hL : FiniteDimensional (IntermediateField.adjoin F {α}) L) (hα : α ∈ L.restrictScalars F) :
    FiniteDimensional (IntermediateField.adjoin F {(⟨α, hα⟩ : L.restrictScalars F)}) (L.restrictScalars F) := by sorry
