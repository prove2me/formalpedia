-- Prove2me | Theorems.hex_d0.hex_18.Thm_GlobalTheory_SplitLevelsBall_isTotallySplitPrime_of_splitsCompletely
-- name    : GlobalTheory.SplitLevelsBall.isTotallySplitPrime_of_splitsCompletely
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:05:03.955427+00:00
-- url     : https://prove2.me/theorems/d01856c0-f5d0-5c1b-aa2f-b76f8e89d828
-- title:
--   Split Levels Ball: is Totally Split Prime of splits Completely
-- statement:
--   The Split Levels Ball construction uses the is Totally Split Prime of splits Completely property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTotallySplitRationalPrimeOfSplitsCompletely.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTotallySplitRationalPrimeOfSplitsCompletely.lean#L30-L33

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_42.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTotallySplitRationalPrimeOfSplitsCompletely
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.SplitLevelsBall

theorem GlobalTheory.SplitLevelsBall.isTotallySplitPrime_of_splitsCompletely :
    ∀ (E : Type) [Field E] [NumberField E] (g : ℕ), SplitsCompletely E g → GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsTotallySplitPrime E g := by sorry
