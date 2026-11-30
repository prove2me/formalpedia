-- Prove2me | Theorems.hex_61.hex_00.Thm_GlobalTheory_LKDef_Example_unitaryOneTwo_rank_eq_three
-- name    : GlobalTheory.LKDef.Example.unitaryOneTwo_rank_eq_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:05:42.008214+00:00
-- url     : https://prove2.me/theorems/61005db3-f29a-5592-a8d1-a4a516df0546
-- title:
--   Example: unitary One Two rank eq three
-- statement:
--   The Example construction uses the unitary One Two rank eq three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L462-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L462-L462

import Mathlib
import Definitions.hex_52.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKDef.Example
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example

theorem GlobalTheory.LKDef.Example.unitaryOneTwo_rank_eq_three : unitaryOneTwoGaussian.n = 3 := by sorry
