-- Prove2me | Theorems.hex_a7.hex_95.Thm_GlobalTheory_LatFacts_dual_dual
-- name    : GlobalTheory.LatFacts.dual_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:24:31.064887+00:00
-- url     : https://prove2.me/theorems/a79534a2-77c1-5eb1-a2ad-5d3c471ab5c3
-- title:
--   Lat Facts: dual dual
-- statement:
--   The Lat Facts construction uses the dual dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TranslatedLatticeAtInfinityFullCovolumeDual.lean#L102-L105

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

theorem GlobalTheory.LatFacts.dual_dual {ι : Type} [Fintype ι] (b : Basis ι ℝ (VecInf E j)) :
    dualAt E j (dualAt E j (Submodule.span ℤ (Set.range b))) = Submodule.span ℤ (Set.range b) := by sorry
