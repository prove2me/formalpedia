-- Prove2me | Theorems.hex_c1.hex_9f.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_map_mem_sup_three
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.map_mem_sup_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:03:17.228461+00:00
-- url     : https://prove2.me/theorems/c19fa0ca-967e-5ed9-a4f2-4762289bb0c5
-- title:
--   Scal Rel Rep Free: map mem sup three
-- statement:
--   The Scal Rel Rep Free construction uses the map mem sup three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L100-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L100-L108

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

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.map_mem_sup_three (φ : S.V →ₗ[E] S.V) {A B C A' B' C' : Submodule (𝓞 E) S.V}
    (hA : ∀ v ∈ A, φ v ∈ A') (hB : ∀ v ∈ B, φ v ∈ B') (hC : ∀ v ∈ C, φ v ∈ C') {v : S.V}
    (hv : v ∈ A ⊔ B ⊔ C) : φ v ∈ A' ⊔ B' ⊔ C' := by sorry
