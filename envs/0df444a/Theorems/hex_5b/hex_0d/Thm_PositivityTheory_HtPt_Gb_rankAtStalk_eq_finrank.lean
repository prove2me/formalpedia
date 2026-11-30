-- Prove2me | Theorems.hex_5b.hex_0d.Thm_PositivityTheory_HtPt_Gb_rankAtStalk_eq_finrank
-- name    : PositivityTheory.HtPt.Gb.rankAtStalk_eq_finrank
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:44:03.554137+00:00
-- url     : https://prove2.me/theorems/5b0d6054-919f-513a-b4f4-096df868d52f
-- title:
--   Gb: rank At Stalk eq finrank
-- statement:
--   The Gb construction uses the rank At Stalk eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsFractionRingOfIntegers.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsFractionRingOfIntegers.lean#L35-L40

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

theorem PositivityTheory.HtPt.Gb.rankAtStalk_eq_finrank {A : Type} [CommRing A] [IsDomain A] (M : Type) [AddCommGroup M]
    [Module A M] (p : PrimeSpectrum A) : rankAtStalk M p = finrank A M := by sorry
