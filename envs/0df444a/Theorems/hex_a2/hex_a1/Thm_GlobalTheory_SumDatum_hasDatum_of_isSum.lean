-- Prove2me | Theorems.hex_a2.hex_a1.Thm_GlobalTheory_SumDatum_hasDatum_of_isSum
-- name    : GlobalTheory.SumDatum.hasDatum_of_isSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:15:53.383133+00:00
-- url     : https://prove2.me/theorems/a2a1e716-d369-55f3-bab5-670fbc21e0fd
-- title:
--   Sum Datum: has Datum of is Sum
-- statement:
--   The Sum Datum construction uses the has Datum of is Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedOfIntegers.lean#L264-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedOfIntegers.lean#L264-L316

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SumDatum

theorem GlobalTheory.SumDatum.hasDatum_of_isSum : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C]
    [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O →
    ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ G G₁ G₂ : PDivGroup p O,
      IsSum G G₁ G₂ → HasDatum hε G₁ → HasDatum hε G₂ → HasDatum hε G := by sorry
