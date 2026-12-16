-- Prove2me | Theorems.hex_51.hex_b6.Thm_GlobalTheory_T_isTotallySplitRationalPrime_of_splitsCompletely
-- name    : GlobalTheory.T.isTotallySplitRationalPrime_of_splitsCompletely
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:48:25.709824+00:00
-- url     : https://prove2.me/theorems/51b6e798-6403-5163-9fb8-41fd16e3faca
-- title:
--   T: is Totally Split Rational Prime of splits Completely
-- statement:
--   The T construction uses the is Totally Split Rational Prime of splits Completely property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTotallySplitRationalPrimeOfSplitsCompletelyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTotallySplitRationalPrimeOfSplitsCompletelyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_42.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTotallySplitRationalPrimeOfSplitsCompletely
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTotallySplitRationalPrimeOfSplitsCompletelyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTotallySplitRationalPrime_of_splitsCompletely : ∀ (E : Type) [Field E] [NumberField E] (g : ℕ), SplitsCompletely E g → GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsTotallySplitPrime E g := by sorry
