-- Prove2me | Theorems.hex_83.hex_a3.Thm_GlobalTheory_orderOf_moving
-- name    : GlobalTheory.orderOf_moving
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:40:02.463708+00:00
-- url     : https://prove2.me/theorems/83a3794e-3a0f-5ba2-a323-19f36d3a2801
-- title:
--   Global Theory: order Of moving
-- statement:
--   The Global Theory construction uses the order Of moving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrderOfEqMaxTwoOfSignNegImplicit.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrderOfEqMaxTwoOfSignNegImplicit.lean#L10-L11

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_79.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrderOfEqMaxTwoOfSignNegImplicit
import Theorems.hex_32.hex_f0.Thm_UpperTheory_KStar_Words_orderOf_moving

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory

theorem GlobalTheory.orderOf_moving (fr : Formalism.HC.Frame) (φ : fr.GG) (h : φ.1.2 = -1) : orderOf φ = Nat.lcm 2 (orderOf φ.2) := by sorry
