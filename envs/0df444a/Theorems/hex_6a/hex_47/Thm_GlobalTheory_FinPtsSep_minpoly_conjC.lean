-- Prove2me | Theorems.hex_6a.hex_47.Thm_GlobalTheory_FinPtsSep_minpoly_conjC
-- name    : GlobalTheory.FinPtsSep.minpoly_conjC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:05:58.337546+00:00
-- url     : https://prove2.me/theorems/6a47634a-ac13-574f-b0db-b988bd4a8aa9
-- title:
--   Fin Pts Sep: minpoly conj C
-- statement:
--   The Fin Pts Sep construction uses the minpoly conj C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCosetsAndFixedPoints.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCosetsAndFixedPoints.lean#L144-L148

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacter
import Definitions.hex_7f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyFormGroupToPadicPointsComponent
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedConjClass
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassNumberCentraliserTorusSeparableStatement
import Definitions.hex_ee.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCosetsAndFixedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinPtsSep
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinPtsSep.minpoly_conjC (G : HTGroup p) (y g : G.Cˣ) :
    minpoly G.F ((y * g * y⁻¹ : G.Cˣ) : G.C) = minpoly G.F (g : G.C) := by sorry
