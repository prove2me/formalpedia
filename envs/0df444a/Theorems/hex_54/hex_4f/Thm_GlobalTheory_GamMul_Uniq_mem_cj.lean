-- Prove2me | Theorems.hex_54.hex_4f.Thm_GlobalTheory_GamMul_Uniq_mem_cj
-- name    : GlobalTheory.GamMul.Uniq.mem_cj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:14.403315+00:00
-- url     : https://prove2.me/theorems/544f9224-d0f0-56cd-b069-1c702045ae2c
-- title:
--   Uniq: mem cj
-- statement:
--   The Uniq construction uses the mem cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L16-L17

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.GamMul.Uniq.mem_cj {x y : G} {P : Subgroup G} : y ∈ cj x P ↔ x⁻¹ * y * x ∈ P := by sorry
