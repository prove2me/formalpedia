-- Prove2me | Theorems.hex_5d.hex_10.Thm_GlobalTheory_JSW_LogPos_sum_pow_star
-- name    : GlobalTheory.JSW.LogPos.sum_pow_star
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:48:14.047134+00:00
-- url     : https://prove2.me/theorems/5d10d524-32a5-51f3-b3f8-e6d90d7c4d6f
-- title:
--   Log Pos: sum pow star
-- statement:
--   The Log Pos construction uses the sum pow star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxLocLConjBound.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxLocLConjBound.lean#L45-L50

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.LogPos

theorem GlobalTheory.JSW.LogPos.sum_pow_star (n : ℕ) (B : Multiset ℂˣ) :
    ((B.map star).map fun b : ℂˣ => (b : ℂ) ^ n).sum = conj (B.map fun b : ℂˣ => (b : ℂ) ^ n).sum := by sorry
