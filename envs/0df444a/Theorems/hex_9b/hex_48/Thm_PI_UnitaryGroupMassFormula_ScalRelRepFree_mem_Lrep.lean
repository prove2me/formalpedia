-- Prove2me | Theorems.hex_9b.hex_48.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Lrep
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.mem_Lrep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:59:36.048123+00:00
-- url     : https://prove2.me/theorems/9b486cdc-8b09-5edb-9cc9-a2cd678614fd
-- title:
--   Scal Rel Rep Free: mem Lrep
-- statement:
--   The Scal Rel Rep Free construction uses the mem Lrep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L88-L90

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V}

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.mem_Lrep {T₀ : E} {G : LFlag S r T₀} {v : S.V} : v ∈ Lrep Λ G ↔ v ∈ Λ ∧ v ∈ orth S (Xsp G) := by sorry
