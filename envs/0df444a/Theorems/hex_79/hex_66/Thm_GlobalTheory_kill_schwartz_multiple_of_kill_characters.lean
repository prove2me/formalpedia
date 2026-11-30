-- Prove2me | Theorems.hex_79.hex_66.Thm_GlobalTheory_kill_schwartz_multiple_of_kill_characters
-- name    : GlobalTheory.kill_schwartz_multiple_of_kill_characters
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:32:02.024272+00:00
-- url     : https://prove2.me/theorems/79669516-65cd-56e6-abb1-318d36e357dc
-- title:
--   Global Theory: kill schwartz multiple of kill characters
-- statement:
--   The Global Theory construction uses the kill schwartz multiple of kill characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalVanishMul.lean#L45-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalVanishMul.lean#L45-L81

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBoundsStatement
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperpositionStatement
import Definitions.hex_c9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegralStatement
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommuteStatement
import Definitions.hex_8f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.kill_schwartz_multiple_of_kill_characters : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : SchwartzMap V ℂ →L[ℂ] ℂ)
    (g : SchwartzMap V ℂ), (∀ (ξ : V →L[ℝ] ℝ) (h : SchwartzMap V ℂ), (∀ x, h x = Complex.exp ((ξ x : ℂ) * Complex.I) * g x) → T h = 0) →
    ∀ (ψ h : SchwartzMap V ℂ), (∀ x, h x = g x * ψ x) → T h = 0 := by sorry
