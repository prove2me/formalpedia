-- Prove2me | Theorems.hex_4d.hex_93.Thm_UpperTheory_finiteDimensional_span_adjoin_orbit_of_commuting
-- name    : UpperTheory.finiteDimensional_span_adjoin_orbit_of_commuting
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:29:12.354913+00:00
-- url     : https://prove2.me/theorems/4d9355ea-23f4-5cde-973e-fa242d83ff70
-- title:
--   Upper Theory: finite Dimensional span adjoin orbit of commuting
-- statement:
--   The Upper Theory construction uses the finite Dimensional span adjoin orbit of commuting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteDimensionalSpanAdjoinOrbitOfCommuting.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteDimensionalSpanAdjoinOrbitOfCommuting.lean#L7-L12

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_79.hex_30.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalSpanAdjoinApplyOfCommutingAlgeb
import Definitions.hex_89.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalSpanAdjoinOrbitOfCommuting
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

theorem UpperTheory.finiteDimensional_span_adjoin_orbit_of_commuting :
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (x : M) (s : Set (Module.End ℂ M)), s.Finite → (∀ a ∈ s, ∀ b ∈ s, a * b = b * a) → (∀ T ∈ s, AlgMod (Submodule.span ℂ {x}) ⊥ T) → FiniteDimensional ℂ (Submodule.span ℂ ((fun T : Module.End ℂ M => T x) '' (Algebra.adjoin ℂ s : Set (Module.End ℂ M)))) := by sorry
