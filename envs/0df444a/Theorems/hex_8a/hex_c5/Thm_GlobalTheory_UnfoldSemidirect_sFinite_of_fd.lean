-- Prove2me | Theorems.hex_8a.hex_c5.Thm_GlobalTheory_UnfoldSemidirect_sFinite_of_fd
-- name    : GlobalTheory.UnfoldSemidirect.sFinite_of_fd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:45.591472+00:00
-- url     : https://prove2.me/theorems/8ac5b4f9-ec67-4d8d-a9a9-3af878e84a30
-- title:
--   Unfold Semidirect: s Finite of fd
-- statement:
--   The Unfold Semidirect construction uses the s Finite of fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L10-L21

import Mathlib
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOneStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroupStatement
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.UnfoldSemidirect

theorem GlobalTheory.UnfoldSemidirect.sFinite_of_fd {X : Type} [Group X] [MeasurableSpace X] (μ : Measure X) (H : Subgroup X)
    (𝓕 : Set X) (hH : Countable H) (hL : ∀ g : X, Measurable (g * ·)) (hμ : μ.IsMulLeftInvariant)
    (h𝓕 : IsFundamentalDomain H 𝓕 μ) (hfin : μ 𝓕 ≠ ⊤) : SFinite μ := by sorry
