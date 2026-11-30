-- Prove2me | Theorems.hex_cd.hex_9d.Thm_PositivityTheory_HtPt_Rb_mIdeal_isMaximal
-- name    : PositivityTheory.HtPt.Rb.mIdeal_isMaximal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:08.996138+00:00
-- url     : https://prove2.me/theorems/cd9da4b2-c9d9-44d7-b068-14ec3c4919bb
-- title:
--   Rb: m Ideal is Maximal
-- statement:
--   The Rb construction uses the m Ideal is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L11-L17

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial

theorem PositivityTheory.HtPt.Rb.mIdeal_isMaximal {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C] (hv : v.Integers R) : (mIdeal v R hv).IsMaximal := by sorry
