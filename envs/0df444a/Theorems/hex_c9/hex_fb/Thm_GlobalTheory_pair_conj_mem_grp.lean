-- Prove2me | Theorems.hex_c9.hex_fb.Thm_GlobalTheory_pair_conj_mem_grp
-- name    : GlobalTheory.pair_conj_mem_grp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:43.54231+00:00
-- url     : https://prove2.me/theorems/c9fb3d31-6ccc-51da-b115-be97d91a23b1
-- title:
--   Global Theory: pair conj mem grp
-- statement:
--   The Global Theory construction uses the pair conj mem grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjByCarryingUnitMemPositiveSimilitudeFormGroup.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjByCarryingUnitMemPositiveSimilitudeFormGroup.lean#L8-L33

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_b7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjByCarryingUnitMemPositiveSimilitudeFormGroup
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
open GlobalTheory

theorem GlobalTheory.pair_conj_mem_grp : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (B y : G.Cˣ) (s : ℚ), 0 < s → 0 < ((P.c : ℚˣ) : ℚ) → (P.β : G.C) = algebraMap ℚ G.C s * (y * B * sh G y) → ((y⁻¹ * P.γ * y, P.c) : G.Cˣ × ℚˣ) ∈ grp G B := by sorry
