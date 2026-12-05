-- Prove2me | Theorems.hex_d9.hex_39.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_embTau_injective
-- name    : GlobalTheory.Survey.EmbeddingValuationsAnti.embTau_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:21:18.083478+00:00
-- url     : https://prove2.me/theorems/d939a556-4f54-50de-af20-659d3ed7212e
-- title:
--   Embedding Valuations Anti: emb Tau injective
-- statement:
--   The Embedding Valuations Anti construction uses the emb Tau injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L80-L81

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.EmbeddingValuationsAnti
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.HeightCounting

theorem GlobalTheory.Survey.EmbeddingValuationsAnti.embTau_injective (D : D7) : Function.Injective (GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.embTau D) := by sorry
