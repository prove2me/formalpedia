-- Prove2me | Theorems.hex_62.hex_16.Thm_GlobalTheory_LatFacts_abs_det_form
-- name    : GlobalTheory.LatFacts.abs_det_form
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:49:59.207055+00:00
-- url     : https://prove2.me/theorems/6216c9f0-7716-5e35-b2eb-0e4fa5fe045a
-- title:
--   Lat Facts: abs det form
-- statement:
--   The Lat Facts construction uses the abs det form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L80-L82

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
open Classical

theorem GlobalTheory.LatFacts.abs_det_form : |(LinearMap.BilinForm.toMatrix (stdB E j) (form E j)).det| = 1 := by sorry
