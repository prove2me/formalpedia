-- Prove2me | Theorems.hex_7e.hex_9e.Thm_GlobalTheory_GamMul_Uniq_dedupe
-- name    : GlobalTheory.GamMul.Uniq.dedupe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:26.609134+00:00
-- url     : https://prove2.me/theorems/7e9e4fbc-6852-502e-85c1-dff4c9efe6d4
-- title:
--   Uniq: dedupe
-- statement:
--   The Uniq construction uses the dedupe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L118-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L118-L142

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

theorem GlobalTheory.GamMul.Uniq.dedupe {α β : Type} [DecidableEq α] (D : α → β) (t₀ : Finset α) :
    ∃ t ⊆ t₀, (∀ x ∈ t₀, ∃ y ∈ t, D x = D y) ∧ ∀ x ∈ t, ∀ y ∈ t, D x = D y → x = y := by sorry
