-- Prove2me | Theorems.hex_9b.hex_d5.Thm_GlobalTheory_Published_TemperedComplex_isIndModel_self
-- name    : GlobalTheory.Published.TemperedComplex.isIndModel_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:46.18755+00:00
-- url     : https://prove2.me/theorems/9bd59895-fa3a-5181-84dd-2dc7ead960b3
-- title:
--   Tempered Complex: is Ind Model self
-- statement:
--   The Tempered Complex construction uses the is Ind Model self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HypothesesDet.lean#L37-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HypothesesDet.lean#L37-L66

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HypothesesDet
import Theorems.hex_ed.hex_3e.Thm_GlobalTheory_Published_TemperedSub_isIndModel_self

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

theorem GlobalTheory.Published.TemperedComplex.isIndModel_self {j : Fin a → ℕ} {W : Flag n a} (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)}
    (hσ : IsURepOn (mats (glPart ε W)) σ) (s : Fin a → ℂ) (μ : Measure ↥(KG ε ⊓ glPart ε W))
    [IsProbabilityMeasure μ] :
    IsIndModel (glPart ε W) (KG ε ⊓ glPart ε W) μ (indFun (glPart ε W) j W σ s) σ
      (LinearMap.proj 1 ∘ₗ Submodule.subtype _) := by sorry
