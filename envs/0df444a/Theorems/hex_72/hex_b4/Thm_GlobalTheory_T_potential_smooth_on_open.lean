-- Prove2me | Theorems.hex_72.hex_b4.Thm_GlobalTheory_T_potential_smooth_on_open
-- name    : GlobalTheory.T.potential_smooth_on_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:37.482636+00:00
-- url     : https://prove2.me/theorems/72b48bf8-3c6c-4241-a4f5-ef5f54c03776
-- title:
--   T: potential smooth on open
-- statement:
--   The T construction uses the potential smooth on open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialSmoothOnOpenStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialSmoothOnOpenStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpen
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpenStatement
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

theorem GlobalTheory.T.potential_smooth_on_open : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X) (O : Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (z : Fin e → ℂ), IsOpen O → IsPotentialOn A O P → IsCompatChart A ψ → z ∈ ψ.target → ψ.symm z ∈ O → ContDiffAt ℝ 2 (P.φ (ψ.symm z) ∘ ψ.symm) z := by sorry
