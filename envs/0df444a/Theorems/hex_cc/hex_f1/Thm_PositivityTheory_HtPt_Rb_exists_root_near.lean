-- Prove2me | Theorems.hex_cc.hex_f1.Thm_PositivityTheory_HtPt_Rb_exists_root_near
-- name    : PositivityTheory.HtPt.Rb.exists_root_near
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:26:57.906915+00:00
-- url     : https://prove2.me/theorems/ccf121b7-4335-4338-90e8-b350f2bd027d
-- title:
--   Rb: exists root near
-- statement:
--   The Rb construction uses the exists root near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L19-L29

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

theorem PositivityTheory.HtPt.Rb.exists_root_near {C : Type} [Field C] [IsAlgClosed C] (v : Valuation C NNReal)
    (P : C[X]) (hP : P.Monic) (r : C) (hr : v (P.eval r) < 1) :
    ∃ z, P.eval z = 0 ∧ v (r - z) < 1 := by sorry
