-- Prove2me | Theorems.hex_4b.hex_18.Thm_GlobalTheory_DoubledFlag_sum_range_double
-- name    : GlobalTheory.DoubledFlag.sum_range_double
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:29:08.144361+00:00
-- url     : https://prove2.me/theorems/4b183671-479b-528c-adc5-8c68876db218
-- title:
--   Doubled Flag: sum range double
-- statement:
--   The Doubled Flag construction uses the sum range double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DoubledFlagSumEqUnipotentDimAndLayerProd.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DoubledFlagSumEqUnipotentDimAndLayerProd.lean#L10-L18

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_8d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.DoubledFlag
open MeasureTheory NumberField Matrix Finset

theorem GlobalTheory.DoubledFlag.sum_range_double {M : Type} [AddCommMonoid M] (a : ℕ) (f : ℕ → M) :
    ∑ s ∈ range (2 * a + 1), f s = ∑ i : Fin a, (f i + f (2 * a - i)) + f a := by sorry
