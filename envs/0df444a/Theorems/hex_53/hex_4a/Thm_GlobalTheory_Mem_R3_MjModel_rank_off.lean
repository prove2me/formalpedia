-- Prove2me | Theorems.hex_53.hex_4a.Thm_GlobalTheory_Mem_R3_MjModel_rank_off
-- name    : GlobalTheory.Mem.R3.MjModel.rank_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:22:03.992311+00:00
-- url     : https://prove2.me/theorems/534ad038-deb0-5c2e-8cba-b40f5865cf09
-- title:
--   Mj Model: rank off
-- statement:
--   The Mj Model construction uses the rank off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingOneApplyDivThree.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingOneApplyDivThree.lean#L75-L76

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

theorem GlobalTheory.Mem.R3.MjModel.rank_off : Module.finrank ℚ (seq1 0).V = 1 ∧ Module.finrank ℚ (seq1 2).V = 1 := by sorry
