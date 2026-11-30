-- Prove2me | Theorems.hex_a8.hex_4f.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_Xplus_iff
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_Xplus_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:59:41.736574+00:00
-- url     : https://prove2.me/theorems/a84fbb54-e53a-5f8c-acfe-556062b7515c
-- title:
--   Scal Rel Rep Free: nl Xplus iff
-- statement:
--   The Scal Rel Rep Free construction uses the nl Xplus iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L245-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L245-L253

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
variable {Λ : Submodule (𝓞 E) S.V} {T₀ : E} {G : LFlag S r T₀} {n : S.V ≃ₗ[E] S.V}

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_Xplus_iff (hn : n ∈ NLam Λ G) {v : S.V} : v ∈ Xplus G ↔ n.symm v ∈ Xplus G := by sorry
