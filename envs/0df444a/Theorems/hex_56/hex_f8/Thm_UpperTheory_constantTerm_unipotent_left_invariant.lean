-- Prove2me | Theorems.hex_56.hex_f8.Thm_UpperTheory_constantTerm_unipotent_left_invariant
-- name    : UpperTheory.constantTerm_unipotent_left_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:44:13.737697+00:00
-- url     : https://prove2.me/theorems/56f8c0a5-eaa1-5cec-b43b-e32f151a203a
-- title:
--   Upper Theory: constant Term unipotent left invariant
-- statement:
--   The Upper Theory construction uses the constant Term unipotent left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ConstantTermUnipotentLeftInvariant.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ConstantTermUnipotentLeftInvariant.lean#L7-L18

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_bd.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermUnipotentLeftInvariant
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

theorem UpperTheory.constantTerm_unipotent_left_invariant :
    ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) (φ : AdelicGLn.AdelicGL K n → ℂ), IsLeftInvariant φ → ∀ (X : UPos n r → AdeleRing (𝓞 K) K) g, constantTerm r φ (unipGL X * g) = constantTerm r φ g := by sorry
