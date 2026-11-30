-- Prove2me | Theorems.hex_49.hex_9c.Thm_GlobalTheory_T_form_bounded_by_positive_potential
-- name    : GlobalTheory.T.form_bounded_by_positive_potential
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:36:51.96843+00:00
-- url     : https://prove2.me/theorems/499cf436-ea44-4aca-9bb8-5fc33893dab8
-- title:
--   T: form bounded by positive potential
-- statement:
--   The T construction uses the form bounded by positive potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormBoundedByPositivePotentialStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormBoundedByPositivePotentialStatement.lean#L7-L8

import Mathlib
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_21.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotentialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.form_bounded_by_positive_potential : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (P Q : LocPot X), IsPotential A P → IsPotential A Q → IsPosPot A Q → ∃ C : ℝ, 0 < C ∧ ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w, |formAt ψ P z w| ≤ C * formAt ψ Q z w := by sorry
