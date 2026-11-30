-- Prove2me | Theorems.hex_78.hex_85.Thm_GlobalTheory_T_orderOf_eq_max_two_of_sign_neg_implicit
-- name    : GlobalTheory.T.orderOf_eq_max_two_of_sign_neg_implicit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:45:18.542944+00:00
-- url     : https://prove2.me/theorems/7885abff-d67d-52d2-aae6-c80342d267fd
-- title:
--   T: order Of eq max two of sign neg implicit
-- statement:
--   The T construction uses the order Of eq max two of sign neg implicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrderOfEqMaxTwoOfSignNegImplicitStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrderOfEqMaxTwoOfSignNegImplicitStatement.lean#L8-L9

import Mathlib
import Definitions.hex_79.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrderOfEqMaxTwoOfSignNegImplicit
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_ce.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrderOfEqMaxTwoOfSignNegImplicitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.orderOf_eq_max_two_of_sign_neg_implicit : ∀ {fr : Formalism.HC.Frame} (φ : fr.GG), φ.1.2 = -1 → orderOf φ = Nat.lcm 2 (orderOf φ.2) := by sorry
