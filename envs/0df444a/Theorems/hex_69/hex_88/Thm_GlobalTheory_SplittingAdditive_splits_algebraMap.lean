-- Prove2me | Theorems.hex_69.hex_88.Thm_GlobalTheory_SplittingAdditive_splits_algebraMap
-- name    : GlobalTheory.SplittingAdditive.splits_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:57.329019+00:00
-- url     : https://prove2.me/theorems/69883e85-c762-4102-bf83-f3887f8b6768
-- title:
--   Splitting Additive: splits algebra Map
-- statement:
--   The Splitting Additive construction uses the splits algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitsAlgebraMap.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitsAlgebraMap.lean#L42-L48

import Mathlib
import Definitions.hex_00.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitsAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SplittingAdditive
open BigOperators

theorem GlobalTheory.SplittingAdditive.splits_algebraMap {G : Type} [Mul G] (A : Subalgebra ℂ (G → ℂ)) (r : ℂ) :
    Splits A (algebraMap ℂ (G → ℂ) r) := by sorry
