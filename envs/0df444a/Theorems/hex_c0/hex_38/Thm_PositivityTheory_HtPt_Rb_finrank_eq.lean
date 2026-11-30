-- Prove2me | Theorems.hex_c0.hex_38.Thm_PositivityTheory_HtPt_Rb_finrank_eq
-- name    : PositivityTheory.HtPt.Rb.finrank_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:31:54.277793+00:00
-- url     : https://prove2.me/theorems/c0387c22-72b0-42dc-8e7c-b660290acd20
-- title:
--   Rb: finrank eq
-- statement:
--   The Rb construction uses the finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L147-L152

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

theorem PositivityTheory.HtPt.Rb.finrank_eq (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (f : ℕ) (hc : Fintype.card F = p ^ f) : Module.finrank (ZMod p) F = f := by sorry
