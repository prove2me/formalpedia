-- Prove2me | Theorems.hex_75.hex_a7.Thm_GlobalTheory_Published_pseudoCoefficientUpq_trivial
-- name    : GlobalTheory.Published.pseudoCoefficientUpq_trivial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:46.87214+00:00
-- url     : https://prove2.me/theorems/75a73aec-1f40-5dfa-b9e6-78a1a8be565e
-- title:
--   Published: pseudo Coefficient Upq trivial
-- statement:
--   The Published construction uses the pseudo Coefficient Upq trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PseudoCoefficientUpqTrivial.lean#L35-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PseudoCoefficientUpqTrivial.lean#L35-L59

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AdelicU Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.pseudoCoefficientUpq_trivial (n : ℕ) (μ : Measure (Formalism.REAL.UJ (allPos n))) [μ.IsHaarMeasure] :
    ∃ h : GlobalTheory.Dec.IsSqIntIrr (allPos n) (fun _ => ContinuousLinearMap.id ℂ ℂ),
      ∃ f : Formalism.REAL.UJ (allPos n) → ℂ, IsBiFinite (Formalism.REAL.KG (allPos n)) f ∧
        IsPseudoCoeff (ujMat (allPos n)) μ (ujRep h.2.2.1) f := by sorry
