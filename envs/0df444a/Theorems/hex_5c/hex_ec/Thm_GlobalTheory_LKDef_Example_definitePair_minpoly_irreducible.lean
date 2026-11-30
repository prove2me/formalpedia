-- Prove2me | Theorems.hex_5c.hex_ec.Thm_GlobalTheory_LKDef_Example_definitePair_minpoly_irreducible
-- name    : GlobalTheory.LKDef.Example.definitePair_minpoly_irreducible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:32.802735+00:00
-- url     : https://prove2.me/theorems/5cec28cd-167d-545c-a176-e280b0dbefd6
-- title:
--   Example: definite Pair minpoly irreducible
-- statement:
--   The Example construction uses the definite Pair minpoly irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L508-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagHermitianTrivialOfSumFourSquares.lean#L508-L509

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

theorem GlobalTheory.LKDef.Example.definitePair_minpoly_irreducible : Irreducible definitePairUnitaryOneTwo.pol := by sorry
