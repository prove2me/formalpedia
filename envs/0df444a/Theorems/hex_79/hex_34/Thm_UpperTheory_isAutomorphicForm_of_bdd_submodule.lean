-- Prove2me | Theorems.hex_79.hex_34.Thm_UpperTheory_isAutomorphicForm_of_bdd_submodule
-- name    : UpperTheory.isAutomorphicForm_of_bdd_submodule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:33:57.199616+00:00
-- url     : https://prove2.me/theorems/79342f6e-7518-52f4-813f-bf22352e2283
-- title:
--   Upper Theory: is Automorphic Form of bdd submodule
-- statement:
--   The Upper Theory construction uses the is Automorphic Form of bdd submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsAutomorphicFormOfBddSubmodule.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsAutomorphicFormOfBddSubmodule.lean#L10-L21

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_6a.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteDimensionalCompactTranslatesOfLevelT
import Definitions.hex_fe.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsZFiniteOfCentreSpan
import Definitions.hex_af.hex_d0.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalSpanRangeOfColumnsMem
import Definitions.hex_1c.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsAutomorphicFormOfBddSubmodule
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

theorem UpperTheory.isAutomorphicForm_of_bdd_submodule :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Submodule ℂ (archSmooth K n)), Bdd S → ∀ φ ∈ S, IsAutomorphicForm φ.1 := by sorry
