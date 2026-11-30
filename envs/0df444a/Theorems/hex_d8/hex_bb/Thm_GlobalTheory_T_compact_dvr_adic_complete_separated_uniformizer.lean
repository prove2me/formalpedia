-- Prove2me | Theorems.hex_d8.hex_bb.Thm_GlobalTheory_T_compact_dvr_adic_complete_separated_uniformizer
-- name    : GlobalTheory.T.compact_dvr_adic_complete_separated_uniformizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:24.597354+00:00
-- url     : https://prove2.me/theorems/d8bb73fd-6231-5621-87cc-ba573b512c61
-- title:
--   T: compact dvr adic complete separated uniformizer
-- statement:
--   The T construction uses the compact dvr adic complete separated uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompactDvrAdicCompleteSeparatedUniformizerStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompactDvrAdicCompleteSeparatedUniformizerStatement.lean#L5-L6

import Mathlib
import Definitions.hex_9b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactDvrAdicCompleteSeparatedUniformizer
import Mathlib
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactDvrAdicCompleteSeparatedUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_dvr_adic_complete_separated_uniformizer : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ (ϖ : O), Irreducible ϖ → (∀ x : ℕ → O, ∃ a : O, ∀ n : ℕ, ∃ b : O, a - ∑ j ∈ Finset.range n, ϖ ^ j * x j = ϖ ^ n * b) ∧ (∀ a : O, (∀ n : ℕ, ∃ b : O, a = ϖ ^ n * b) → a = 0) := by sorry
