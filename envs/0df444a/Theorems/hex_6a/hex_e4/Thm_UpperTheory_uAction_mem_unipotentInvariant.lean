-- Prove2me | Theorems.hex_6a.hex_e4.Thm_UpperTheory_uAction_mem_unipotentInvariant
-- name    : UpperTheory.uAction_mem_unipotentInvariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:44:48.368166+00:00
-- url     : https://prove2.me/theorems/6ae45e59-e443-57ad-8a78-e65def589b1a
-- title:
--   Upper Theory: u Action mem unipotent Invariant
-- statement:
--   The Upper Theory construction uses the u Action mem unipotent Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/UActionMemUnipotentInvariant.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/UActionMemUnipotentInvariant.lean#L6-L12

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_29.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UActionMemUnipotentInvariant
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

theorem UpperTheory.uAction_mem_unipotentInvariant :
    ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) (u : UEnv K n), ∀ ψ ∈ NInv K n r, uAction u ψ ∈ NInv K n r := by sorry
