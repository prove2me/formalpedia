-- Prove2me | Theorems.hex_6a.hex_38.Thm_UpperTheory_N_Num_one_le_sN
-- name    : UpperTheory.N.Num.one_le_sN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:19.341978+00:00
-- url     : https://prove2.me/theorems/6a381409-d306-471e-8d08-3bf08718c0b7
-- title:
--   Num: one le s N
-- statement:
--   The Num construction uses the one le s N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/CyclotomicWeightExponentLe.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/CyclotomicWeightExponentLe.lean#L8-L8

import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l N h : ℕ} {y : ℝ}

theorem UpperTheory.N.Num.one_le_sN (l N : ℕ) : 1 ≤ sN l N := by sorry
