-- Prove2me | Theorems.hex_c1.hex_48.Thm_GlobalTheory_T_positive_potential_form_pos
-- name    : GlobalTheory.T.positive_potential_form_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:31:23.824231+00:00
-- url     : https://prove2.me/theorems/c1488a4b-ed98-5ca1-9a0d-239bff576c83
-- title:
--   T: positive potential form pos
-- statement:
--   The T construction uses the positive potential form pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialFormPosStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialFormPosStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialFormPos
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialFormPosStatement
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

theorem GlobalTheory.T.positive_potential_form_pos : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsPotential A P → IsPosPot A P → IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w : Fin e → ℂ, w ≠ 0 → 0 < formAt ψ P z w := by sorry
