-- Prove2me | Theorems.hex_79.hex_60.Thm_GlobalTheory_T_two_le_rootDiscriminant_and_split_arithmetic_conditions
-- name    : GlobalTheory.T.two_le_rootDiscriminant_and_split_arithmetic_conditions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:39:58.052886+00:00
-- url     : https://prove2.me/theorems/796055f1-f5bb-5f1b-9643-a007a8b8e045
-- title:
--   T: two le root Discriminant and split arithmetic conditions
-- statement:
--   The T construction uses the two le root Discriminant and split arithmetic conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoLeRootDiscriminantAndSplitArithmeticConditionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoLeRootDiscriminantAndSplitArithmeticConditionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoLeRootDiscriminantAndSplitArithmeticCondition
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_57.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoLeRootDiscriminantAndSplitArithmeticConditionStatement
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.two_le_rootDiscriminant_and_split_arithmetic_conditions : ∀ D : D7, 2 ≤ D.host.rdE ∧ ArithmeticConditionsOfDatum D := by sorry
