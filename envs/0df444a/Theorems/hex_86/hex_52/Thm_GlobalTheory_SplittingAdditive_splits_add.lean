-- Prove2me | Theorems.hex_86.hex_52.Thm_GlobalTheory_SplittingAdditive_splits_add
-- name    : GlobalTheory.SplittingAdditive.splits_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:38.665719+00:00
-- url     : https://prove2.me/theorems/86528cbb-976c-40bb-9646-6b495a370624
-- title:
--   Splitting Additive: splits add
-- statement:
--   The Splitting Additive construction uses the splits add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitsAlgebraMap.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitsAlgebraMap.lean#L11-L22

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

theorem GlobalTheory.SplittingAdditive.splits_add {G : Type} [Mul G] (A : Subalgebra ℂ (G → ℂ)) {p q : G → ℂ}
    (hp : Splits A p) (hq : Splits A q) : Splits A (p + q) := by sorry
