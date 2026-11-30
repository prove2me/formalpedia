-- Prove2me | Theorems.hex_ab.hex_16.Thm_GlobalTheory_EisM_pet_linear
-- name    : GlobalTheory.EisM.pet_linear
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:28:50.314164+00:00
-- url     : https://prove2.me/theorems/ab16a62a-0961-4f76-ab05-fa43903cee1f
-- title:
--   Eis M: pet linear
-- statement:
--   The Eis M construction uses the pet linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HalfPeterssonIntegralWeightedLinearForms.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HalfPeterssonIntegralWeightedLinearForms.lean#L23-L46

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_06.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrablePeterssonIntegrandModerateGrowthStatement
import Definitions.hex_99.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthQExpansionOfCoeffPolynomialGrowStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_36.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralWeightedLinearForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.pet_linear : ∀ (k L L' N : ℕ) (ε : DirichletCharacter ℂ N) (ρ : ℍ → ℝ), 1 ≤ k → 0 < L' → N ∣ L' → Wt L ρ → (∀ (h a b : ℕ → ℂ) (x y : ℂ), CF k L' (ch ε) h → PolyB a → PolyB b → pet k ρ (qs h) (qs (x • a + y • b)) = x * pet k ρ (qs h) (qs a) + y * pet k ρ (qs h) (qs b)) ∧ ∀ (h h' a : ℕ → ℂ) (x y : ℂ), CF k L' (ch ε) h → CF k L' (ch ε) h' → PolyB a → pet k ρ (fun τ => x * qs h τ + y * qs h' τ) (qs a) = conj x * pet k ρ (qs h) (qs a) + conj y * pet k ρ (qs h') (qs a) := by sorry
