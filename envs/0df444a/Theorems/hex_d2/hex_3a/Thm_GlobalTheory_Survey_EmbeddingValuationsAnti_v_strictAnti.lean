-- Prove2me | Theorems.hex_d2.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_v_strictAnti
-- name    : GlobalTheory.Survey.EmbeddingValuationsAnti.v_strictAnti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:18.104576+00:00
-- url     : https://prove2.me/theorems/d23a49a5-7fc3-5064-9166-30c8d762f1dd
-- title:
--   Embedding Valuations Anti: v strict Anti
-- statement:
--   The Embedding Valuations Anti construction uses the v strict Anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L10-L24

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

theorem GlobalTheory.Survey.EmbeddingValuationsAnti.v_strictAnti {R : Ranks} (P : HCParam R) : StrictAnti P.v := by sorry
