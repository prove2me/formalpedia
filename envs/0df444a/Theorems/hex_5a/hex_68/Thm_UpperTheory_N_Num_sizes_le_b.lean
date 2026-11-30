-- Prove2me | Theorems.hex_5a.hex_68.Thm_UpperTheory_N_Num_sizes_le_b
-- name    : UpperTheory.N.Num.sizes_le_b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:05:15.616124+00:00
-- url     : https://prove2.me/theorems/5a68a76f-0f14-42d5-bdbe-89823c33a5eb
-- title:
--   Num: sizes le b
-- statement:
--   The Num construction uses the sizes le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L43-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumParameters.lean#L43-L79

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

theorem UpperTheory.N.Num.sizes_le_b (L : SizeData₂ D) (P : ParameterChoice' D L) :
    L.Sc ≤ L.sc.b ∧ L.etaSz ≤ L.sc.b ∧ (D.R.t : ℝ) ≤ L.sc.b := by sorry
