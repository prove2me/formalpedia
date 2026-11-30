-- Prove2me | Theorems.hex_d7.hex_38.Thm_GlobalTheory_CMVal_LatEnt_relIndex_congr_radN_ne_zero
-- name    : GlobalTheory.CMVal.LatEnt.relIndex_congr_radN_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:11.015892+00:00
-- url     : https://prove2.me/theorems/d7385175-8f7f-58e7-8b19-14914d3bee99
-- title:
--   Lat Ent: rel Index congr rad N ne zero
-- statement:
--   The Lat Ent construction uses the rel Index congr rad N ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitCongruenceSubgroupRelIndexNeZero.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitCongruenceSubgroupRelIndexNeZero.lean#L11-L36

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt

theorem GlobalTheory.CMVal.LatEnt.relIndex_congr_radN_ne_zero : ∀ (E : Type) [Field E] [NumberField E] (N : ℕ), 0 < N →
    (congr (radN E N)).relIndex (congr (fun _ => 1)) ≠ 0 := by sorry
