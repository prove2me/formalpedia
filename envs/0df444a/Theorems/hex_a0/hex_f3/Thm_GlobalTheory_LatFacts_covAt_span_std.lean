-- Prove2me | Theorems.hex_a0.hex_f3.Thm_GlobalTheory_LatFacts_covAt_span_std
-- name    : GlobalTheory.LatFacts.covAt_span_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:49:52.210219+00:00
-- url     : https://prove2.me/theorems/a0f3b930-9676-59a7-a16b-8bf235b229ce
-- title:
--   Lat Facts: cov At span std
-- statement:
--   The Lat Facts construction uses the cov At span std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L44-L47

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

theorem GlobalTheory.LatFacts.covAt_span_std (b : Basis (Idx E j) ℝ (VecInf E j)) :
    covAt E j (Submodule.span ℤ (Set.range b)) = |(stdB E j).det b| := by sorry
