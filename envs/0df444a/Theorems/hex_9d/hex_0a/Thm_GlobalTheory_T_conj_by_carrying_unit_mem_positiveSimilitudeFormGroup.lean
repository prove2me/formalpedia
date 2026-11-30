-- Prove2me | Theorems.hex_9d.hex_0a.Thm_GlobalTheory_T_conj_by_carrying_unit_mem_positiveSimilitudeFormGroup
-- name    : GlobalTheory.T.conj_by_carrying_unit_mem_positiveSimilitudeFormGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:41:35.746146+00:00
-- url     : https://prove2.me/theorems/9d0acc8f-9bf1-5b2b-b56a-fd2030ec2a7b
-- title:
--   T: conj by carrying unit mem positive Similitude Form Group
-- statement:
--   The T construction uses the conj by carrying unit mem positive Similitude Form Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjByCarryingUnitMemPositiveSimilitudeFormGroupStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjByCarryingUnitMemPositiveSimilitudeFormGroupStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjByCarryingUnitMemPositiveSimilitudeFormGroup
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjByCarryingUnitMemPositiveSimilitudeFormGroupStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.T.conj_by_carrying_unit_mem_positiveSimilitudeFormGroup : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (B y : G.Cˣ) (s : ℚ), 0 < s → 0 < ((P.c : ℚˣ) : ℚ) → (P.β : G.C) = algebraMap ℚ G.C s * (y * B * sh G y) → ((y⁻¹ * P.γ * y, P.c) : G.Cˣ × ℚˣ) ∈ grp G B := by sorry
