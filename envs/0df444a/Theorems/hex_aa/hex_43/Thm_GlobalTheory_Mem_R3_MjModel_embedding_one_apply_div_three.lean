-- Prove2me | Theorems.hex_aa.hex_43.Thm_GlobalTheory_Mem_R3_MjModel_embedding_one_apply_div_three
-- name    : GlobalTheory.Mem.R3.MjModel.embedding_one_apply_div_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:23:04.450464+00:00
-- url     : https://prove2.me/theorems/aa438b32-b21b-5cbc-bc0f-116f8aa5cf4f
-- title:
--   Mj Model: embedding one apply div three
-- statement:
--   The Mj Model construction uses the embedding one apply div three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingOneApplyDivThree.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingOneApplyDivThree.lean#L46-L46

import Mathlib
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MapSeqIndAll
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingOneApplyDivThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.MjModel
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.Mem.R3.MjModel.embedding_one_apply_div_three (x : Fin 1 → ℚ) : map1 1 x = (x 0 : ℂ) / 3 := by sorry
