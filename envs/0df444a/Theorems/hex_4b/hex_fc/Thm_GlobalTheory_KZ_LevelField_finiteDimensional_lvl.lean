-- Prove2me | Theorems.hex_4b.hex_fc.Thm_GlobalTheory_KZ_LevelField_finiteDimensional_lvl
-- name    : GlobalTheory.KZ.LevelField.finiteDimensional_lvl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:34:15.707648+00:00
-- url     : https://prove2.me/theorems/4bfc7bf0-3ffe-5521-904b-5d57aa6c5c49
-- title:
--   Level Field: finite Dimensional lvl
-- statement:
--   The Level Field construction uses the finite Dimensional lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelFunctionsIntermediateField.lean#L44-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelFunctionsIntermediateField.lean#L44-L64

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
open GlobalTheory.FN.LevelGal

theorem GlobalTheory.KZ.LevelField.finiteDimensional_lvl {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε)
    (hj : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) (M : ℕ) (hM : 0 < M) :
    FiniteDimensional (IntermediateField.adjoin Ω {X.jK}) (lvl X M) := by sorry
