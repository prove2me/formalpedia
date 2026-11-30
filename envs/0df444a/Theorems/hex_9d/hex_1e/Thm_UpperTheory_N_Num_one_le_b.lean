-- Prove2me | Theorems.hex_9d.hex_1e.Thm_UpperTheory_N_Num_one_le_b
-- name    : UpperTheory.N.Num.one_le_b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:21:07.958668+00:00
-- url     : https://prove2.me/theorems/9d1e5413-c56e-448a-84cd-103916b7e0ec
-- title:
--   Num: one le b
-- statement:
--   The Num construction uses the one le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L26-L26

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}

theorem UpperTheory.N.Num.one_le_b (L : SizeData₂ D) : 1 ≤ L.sc.b := by sorry
