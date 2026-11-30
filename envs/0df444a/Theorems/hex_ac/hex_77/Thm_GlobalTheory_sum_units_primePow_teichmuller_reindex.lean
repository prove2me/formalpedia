-- Prove2me | Theorems.hex_ac.hex_77.Thm_GlobalTheory_sum_units_primePow_teichmuller_reindex
-- name    : GlobalTheory.sum_units_primePow_teichmuller_reindex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:45.537049+00:00
-- url     : https://prove2.me/theorems/ac77910d-906d-5f95-939e-0d884c3ecd73
-- title:
--   Global Theory: sum units prime Pow teichmuller reindex
-- statement:
--   The Global Theory construction uses the sum units prime Pow teichmuller reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumUnitsPrimePowTeichmullerReindex.lean#L8-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumUnitsPrimePowTeichmullerReindex.lean#L8-L74

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_fe.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumUnitsPrimePowTeichmullerReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory

theorem GlobalTheory.sum_units_primePow_teichmuller_reindex :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (m : ℕ) (A : Type) [AddCommMonoid A] (f : ZMod (p ^ (m + 1)) → A),
      ∑ b : (ZMod (p ^ (m + 1)))ˣ, f (b : ZMod (p ^ (m + 1))) =
        ∑ c : (ZMod p)ˣ, ∑ l ∈ Finset.range (p ^ m),
          f ((((c : ZMod p).val ^ (p ^ m) * (1 + p) ^ l : ℕ)) : ZMod (p ^ (m + 1))) := by sorry
