-- Prove2me | Theorems.hex_d8.hex_35.Thm_GlobalTheory_strongContragredient_apply
-- name    : GlobalTheory.strongContragredient_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:01:50.962387+00:00
-- url     : https://prove2.me/theorems/d835b89b-4c85-4876-9221-16af09ae75b3
-- title:
--   Global Theory: strong Contragredient apply
-- statement:
--   The Global Theory construction uses the strong Contragredient apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/NormDetStrongContragredientDomRestrictAnnihilato.lean#L267-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/NormDetStrongContragredientDomRestrictAnnihilato.lean#L267-L268

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormDetStrongContragredientDomRestrictAnnihilato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory
variable {𝕜 : Type*} [RCLike 𝕜]
variable {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
open InnerProductSpace
variable [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 X]

theorem GlobalTheory.strongContragredient_apply (T : V ≃ₗ[𝕜] W) (φ : StrongDual 𝕜 V) (y : W) :
    strongContragredient T φ y = φ (T.symm y) := by sorry

attribute [defeq] GlobalTheory.strongContragredient_apply
