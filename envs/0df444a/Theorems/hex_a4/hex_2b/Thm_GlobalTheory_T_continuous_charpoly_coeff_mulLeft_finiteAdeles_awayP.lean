-- Prove2me | Theorems.hex_a4.hex_2b.Thm_GlobalTheory_T_continuous_charpoly_coeff_mulLeft_finiteAdeles_awayP
-- name    : GlobalTheory.T.continuous_charpoly_coeff_mulLeft_finiteAdeles_awayP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:04.02164+00:00
-- url     : https://prove2.me/theorems/a42b1907-f67b-5182-b111-58ca5bde14c7
-- title:
--   T: continuous charpoly coeff mul Left finite Adeles away P
-- statement:
--   The T construction uses the continuous charpoly coeff mul Left finite Adeles away P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayPStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayPStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_81.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayPStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_charpoly_coeff_mulLeft_finiteAdeles_awayP : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (k : ℕ), Continuous fun g : G.GAf => (LinearMap.charpoly (LinearMap.mulLeft (AfP p) (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C))).coeff k := by sorry
