-- Prove2me | Theorems.hex_51.hex_39.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_neg_b_lt_v
-- name    : GlobalTheory.Survey.EmbeddingValuationsAnti.neg_b_lt_v
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:21:30.734556+00:00
-- url     : https://prove2.me/theorems/51392eab-187e-5f24-958d-fbde364af00b
-- title:
--   Embedding Valuations Anti: neg b lt v
-- statement:
--   The Embedding Valuations Anti construction uses the neg b lt v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L45-L56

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

theorem GlobalTheory.Survey.EmbeddingValuationsAnti.neg_b_lt_v {R : Ranks} (P : HCParam R) (i : Fin (R.k - 1)) (j : Fin R.m) : -P.b j < P.v i := by sorry
