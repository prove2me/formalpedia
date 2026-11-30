-- Prove2me | Theorems.hex_9c.hex_cc.Thm_PositivityTheory_HtPt_Gb_isFractionRing_of_integers
-- name    : PositivityTheory.HtPt.Gb.isFractionRing_of_integers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:09.084492+00:00
-- url     : https://prove2.me/theorems/9ccc83bc-3369-503b-ba7a-d6d677a99720
-- title:
--   Gb: is Fraction Ring of integers
-- statement:
--   The Gb construction uses the is Fraction Ring of integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsFractionRingOfIntegers.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsFractionRingOfIntegers.lean#L10-L17

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_5e.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsFractionRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open scoped nonZeroDivisors

theorem PositivityTheory.HtPt.Gb.isFractionRing_of_integers {C : Type} [Field C] {v : Valuation C NNReal} {O : Type}
    [CommRing O] [Algebra O C] (hv : v.Integers O) : IsFractionRing O C := by sorry
