-- Prove2me | Theorems.hex_b3.hex_9b.Thm_GlobalTheory_Published_TemperedComplex_exists_haar
-- name    : GlobalTheory.Published.TemperedComplex.exists_haar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:08.672962+00:00
-- url     : https://prove2.me/theorems/b39bb889-c1f3-5a6c-90dd-d08cfb49abf8
-- title:
--   Tempered Complex: exists haar
-- statement:
--   The Tempered Complex construction uses the exists haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HypothesesDet.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HypothesesDet.lean#L25-L30

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HypothesesDet
import Theorems.hex_33.hex_f4.Thm_GlobalTheory_Published_TemperedSub_exists_haar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.FlagMeas.Model
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedComplex
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.TemperedComplex.exists_haar {j : Fin a → ℕ} {W : Flag n a} (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) :
    ∃ μ : Measure ↥(KG ε ⊓ glPart ε W), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by sorry
