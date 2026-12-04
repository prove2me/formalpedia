-- Prove2me | Theorems.hex_c6.hex_6b.Thm_UpperTheory_finiteDimensional_of_finiteDimensional_levi_slices
-- name    : UpperTheory.finiteDimensional_of_finiteDimensional_levi_slices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:03:12.697091+00:00
-- url     : https://prove2.me/theorems/c66b35b4-2ce6-5259-90da-4804a24ad2d3
-- title:
--   Upper Theory: finite Dimensional of finite Dimensional levi slices
-- statement:
--   The Upper Theory construction uses the finite Dimensional of finite Dimensional levi slices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteDimensionalOfFiniteDimensionalLeviSlices.lean#L11-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteDimensionalOfFiniteDimensionalLeviSlices.lean#L11-L65

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_6d.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsRestrictionBlockEmbeddingIntertwinesLie
import Definitions.hex_f7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalMapOfSeparatelyFinite
import Definitions.hex_6a.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteDimensionalCompactTranslatesOfLevelT
import Definitions.hex_b7.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UpperTriangularEqUnipotentMulLevi
import Definitions.hex_98.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalOfFiniteDimensionalLeviSlices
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

theorem UpperTheory.finiteDimensional_of_finiteDimensional_levi_slices :
    ∀ (K : Type) [Field K] [NumberField K] (r s : ℕ) (S : Submodule ℂ (archSmooth K (r + s))), S ≤ NInv K (r + s) r → Sat S → Level S → Types S → FiniteDimensional ℂ (slSp (e1 r s) (Set.range (emb (e2 r s))) S) → FiniteDimensional ℂ (slSp (e2 r s) (Set.range (emb (e1 r s))) S) → FiniteDimensional ℂ S := by sorry
