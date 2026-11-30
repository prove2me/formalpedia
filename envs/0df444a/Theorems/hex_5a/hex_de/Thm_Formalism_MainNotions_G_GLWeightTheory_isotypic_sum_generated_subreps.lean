-- Prove2me | Theorems.hex_5a.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_sum_generated_subreps
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_sum_generated_subreps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:03.75827+00:00
-- url     : https://prove2.me/theorems/5ade82c5-3f53-5bff-9ea5-a545978154ca
-- title:
--   GLWeight Theory: isotypic sum generated subreps
-- statement:
--   The GLWeight Theory construction uses the isotypic sum generated subreps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesStable.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesStable.lean#L121-L138

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_e7.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_sum_generated_subreps (E : GLOps n K V) (lam : Fin n → ℤ) {k : ℕ} (h : Fin k → V)
    (hspan : highestWeightVectors E lam ≤ Submodule.span K (Set.range h)) (Y : V) (hY : Y ∈ isoSub E lam) :
    ∃ y : Fin k → V, (∀ j, y j ∈ generatedSubrep E (h j)) ∧ Y = ∑ j, y j := by sorry
