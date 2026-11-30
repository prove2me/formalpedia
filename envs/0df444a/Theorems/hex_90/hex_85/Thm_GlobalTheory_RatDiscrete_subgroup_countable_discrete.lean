-- Prove2me | Theorems.hex_90.hex_85.Thm_GlobalTheory_RatDiscrete_subgroup_countable_discrete
-- name    : GlobalTheory.RatDiscrete.subgroup_countable_discrete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:48:50.169056+00:00
-- url     : https://prove2.me/theorems/9085d5d1-710b-5e3e-a671-a122ab337c5c
-- title:
--   Rat Discrete: subgroup countable discrete
-- statement:
--   The Rat Discrete construction uses the subgroup countable discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalPointsCountableDiscreteSubgroupAdelic.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalPointsCountableDiscreteSubgroupAdelic.lean#L10-L12

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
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
open GlobalTheory GlobalTheory.RatDiscrete

theorem GlobalTheory.RatDiscrete.subgroup_countable_discrete : ∀ (I : AutInst), (∃ Γ : Subgroup I.GA, (Γ : Set I.GA) = I.GFset) ∧ I.GFset.Countable ∧ ∀ C : Set I.GA, IsCompact C → (I.GFset ∩ C).Finite := by sorry
