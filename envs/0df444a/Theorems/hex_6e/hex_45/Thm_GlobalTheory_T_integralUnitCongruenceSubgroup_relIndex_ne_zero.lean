-- Prove2me | Theorems.hex_6e.hex_45.Thm_GlobalTheory_T_integralUnitCongruenceSubgroup_relIndex_ne_zero
-- name    : GlobalTheory.T.integralUnitCongruenceSubgroup_relIndex_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:46:33.79602+00:00
-- url     : https://prove2.me/theorems/6e45f8c0-24e4-507e-a624-0d2fc032c740
-- title:
--   T: integral Unit Congruence Subgroup rel Index ne zero
-- statement:
--   The T construction uses the integral Unit Congruence Subgroup rel Index ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZero
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integralUnitCongruenceSubgroup_relIndex_ne_zero : ∀ (E : Type) [Field E] [NumberField E] (N : ℕ), 0 < N → (congr (radN E N)).relIndex (congr (fun _ => 1)) ≠ 0 := by sorry
