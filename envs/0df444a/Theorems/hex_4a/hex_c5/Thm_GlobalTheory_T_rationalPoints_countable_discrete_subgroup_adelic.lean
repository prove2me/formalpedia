-- Prove2me | Theorems.hex_4a.hex_c5.Thm_GlobalTheory_T_rationalPoints_countable_discrete_subgroup_adelic
-- name    : GlobalTheory.T.rationalPoints_countable_discrete_subgroup_adelic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:47:59.419667+00:00
-- url     : https://prove2.me/theorems/4ac5e719-9fd8-5b8e-8525-b3c555903c9b
-- title:
--   T: rational Points countable discrete subgroup adelic
-- statement:
--   The T construction uses the rational Points countable discrete subgroup adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalPointsCountableDiscreteSubgroupAdelicStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalPointsCountableDiscreteSubgroupAdelicStatement.lean#L7-L8

import Mathlib
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ef.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalPoints_countable_discrete_subgroup_adelic : ∀ (I : AutInst), (∃ Γ : Subgroup I.GA, (Γ : Set I.GA) = I.GFset) ∧ I.GFset.Countable ∧ ∀ C : Set I.GA, IsCompact C → (I.GFset ∩ C).Finite := by sorry
