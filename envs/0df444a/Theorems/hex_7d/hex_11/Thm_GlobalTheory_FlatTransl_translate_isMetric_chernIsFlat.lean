-- Prove2me | Theorems.hex_7d.hex_11.Thm_GlobalTheory_FlatTransl_translate_isMetric_chernIsFlat
-- name    : GlobalTheory.FlatTransl.translate_isMetric_chernIsFlat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:02:05.366819+00:00
-- url     : https://prove2.me/theorems/7d11ed5a-9b51-44d1-a1f6-eaf66b90bbcb
-- title:
--   Flat Transl: translate is Metric chern Is Flat
-- statement:
--   The Flat Transl construction uses the translate is Metric chern Is Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlat.lean#L92-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlat.lean#L92-L119

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTransl

theorem GlobalTheory.FlatTransl.translate_isMetric_chernIsFlat : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ),
    IsMetric B τ M j h → ChernIsFlat B τ h → ∀ x : Fl g,
    IsMetric B τ M (translPullFactor τ x j) (fun P => h (transl τ x P)) ∧
      ChernIsFlat B τ (fun P => h (transl τ x P)) := by sorry
