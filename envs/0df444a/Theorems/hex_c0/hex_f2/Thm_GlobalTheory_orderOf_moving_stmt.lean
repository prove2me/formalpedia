-- Prove2me | Theorems.hex_c0.hex_f2.Thm_GlobalTheory_orderOf_moving_stmt
-- name    : GlobalTheory.orderOf_moving_stmt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:37.146315+00:00
-- url     : https://prove2.me/theorems/c0f2dfca-1287-5a3f-85b9-a5e4bd9b32a0
-- title:
--   Global Theory: order Of moving stmt
-- statement:
--   The Global Theory construction uses the order Of moving stmt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrderOfEqMaxTwoOfSignNegImplicit.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrderOfEqMaxTwoOfSignNegImplicit.lean#L13-L14

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_79.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrderOfEqMaxTwoOfSignNegImplicit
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

theorem GlobalTheory.orderOf_moving_stmt : ∀ {fr : Formalism.HC.Frame} (φ : fr.GG), φ.1.2 = -1 → orderOf φ = Nat.lcm 2 (orderOf φ.2) := by sorry
