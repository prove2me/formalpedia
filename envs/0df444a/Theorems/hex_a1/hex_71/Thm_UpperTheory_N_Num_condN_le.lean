-- Prove2me | Theorems.hex_a1.hex_71.Thm_UpperTheory_N_Num_condN_le
-- name    : UpperTheory.N.Num.condN_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:06.336512+00:00
-- url     : https://prove2.me/theorems/a171fb97-2d58-5ad8-bba3-c13500a6af66
-- title:
--   Num: cond N le
-- statement:
--   The Num construction uses the cond N le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L28-L41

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

theorem UpperTheory.N.Num.condN_le (L : SizeData₂ D) (P : ParameterChoice' D L) : (D.host.condN : ℝ) ≤ L.sc.b := by sorry
