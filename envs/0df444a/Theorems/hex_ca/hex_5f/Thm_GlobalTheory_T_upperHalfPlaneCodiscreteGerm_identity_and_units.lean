-- Prove2me | Theorems.hex_ca.hex_5f.Thm_GlobalTheory_T_upperHalfPlaneCodiscreteGerm_identity_and_units
-- name    : GlobalTheory.T.upperHalfPlaneCodiscreteGerm_identity_and_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:45.977575+00:00
-- url     : https://prove2.me/theorems/ca5f4242-6da5-5fd0-a09f-e1b29d488c78
-- title:
--   T: upper Half Plane Codiscrete Germ identity and units
-- statement:
--   The T construction uses the upper Half Plane Codiscrete Germ identity and units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnits
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.upperHalfPlaneCodiscreteGerm_identity_and_units : Nontrivial Mero ∧ (∀ a b : ℂ → ℂ, DifferentiableOn ℂ a Hs → DifferentiableOn ℂ b Hs → (a : Mero) = (b : Mero) → ∀ z ∈ Hs, a z = b z) ∧ ∀ a : ℂ → ℂ, DifferentiableOn ℂ a Hs → (a : Mero) ≠ 0 → (∀ᶠ z in Filter.codiscreteWithin Hs, a z ≠ 0) ∧ IsUnit (a : Mero) := by sorry
