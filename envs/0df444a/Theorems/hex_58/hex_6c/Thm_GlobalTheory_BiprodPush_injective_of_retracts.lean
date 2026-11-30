-- Prove2me | Theorems.hex_58.hex_6c.Thm_GlobalTheory_BiprodPush_injective_of_retracts
-- name    : GlobalTheory.BiprodPush.injective_of_retracts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:19.158572+00:00
-- url     : https://prove2.me/theorems/586c092b-4f15-5f41-9892-6f4b810ab7f1
-- title:
--   Biprod Push: injective of retracts
-- statement:
--   The Biprod Push construction uses the injective of retracts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBiproductChainMapOfInjectiveFamily.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBiproductChainMapOfInjectiveFamily.lean#L61-L65

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBiproductChainMapOfInjectiveFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.BiprodPush

theorem GlobalTheory.BiprodPush.injective_of_retracts {C : Type*} [Category C] [Preadditive C] {ι : Type} [Fintype ι] {X : C} (Y : ι → C)
    [∀ j, Injective (Y j)] (p : ∀ j, X ⟶ Y j) (i : ∀ j, Y j ⟶ X) (h : ∑ j, p j ≫ i j = 𝟙 X) : Injective X := by sorry
