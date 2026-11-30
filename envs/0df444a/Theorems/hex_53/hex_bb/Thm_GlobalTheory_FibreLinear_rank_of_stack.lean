-- Prove2me | Theorems.hex_53.hex_bb.Thm_GlobalTheory_FibreLinear_rank_of_stack
-- name    : GlobalTheory.FibreLinear.rank_of_stack
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:29.642898+00:00
-- url     : https://prove2.me/theorems/53bba093-adad-5f0b-a63d-3944cf94f487
-- title:
--   Fibre Linear: rank of stack
-- statement:
--   The Fibre Linear construction uses the rank of stack property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L79-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L79-L90

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreLinear
variable {k : Type} [Field k] [TopologicalSpace k]

theorem GlobalTheory.FibreLinear.rank_of_stack {ρ e d : ℕ} (Y₁ : Matrix (Fin ρ) (Fin d) k) (Y₂ : Matrix (Fin e) (Fin d) k)
    (h : (stack (Y₁, Y₂)).rank = ρ + e) : Y₁.rank = ρ := by sorry
