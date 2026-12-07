-- Prove2me | Theorems.hex_a9.hex_4f.Thm_GlobalTheory_SepSum_dyadic
-- name    : GlobalTheory.SepSum.dyadic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:08:03.165175+00:00
-- url     : https://prove2.me/theorems/a94f04e2-9e22-52ce-8646-1c7bf0579a67
-- title:
--   Sep Sum: dyadic
-- statement:
--   The Sep Sum construction uses the dyadic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProductWeightsLeOfSeparatedGeometricMean.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProductWeightsLeOfSeparatedGeometricMean.lean#L23-L34

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProductWeightsLeOfSeparatedGeometricMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SepPer Finset
open GlobalTheory GlobalTheory.SepSum
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

theorem GlobalTheory.SepSum.dyadic (x : ℝ) (hx : 0 ≤ x) :
    (2 : ℝ) ^ Nat.log 2 ⌊1 + x⌋₊ ≤ 1 + x ∧ 1 + x < (2 : ℝ) ^ (Nat.log 2 ⌊1 + x⌋₊ + 1) := by sorry
