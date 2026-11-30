-- Prove2me | Theorems.hex_d1.hex_e9.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projection_commutes_monoid
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_projection_commutes_monoid
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:32:09.87338+00:00
-- url     : https://prove2.me/theorems/d1e9c182-1e02-57db-b5d4-e077025e939e
-- title:
--   GLWeight Theory: isotypic projection commutes monoid
-- statement:
--   The GLWeight Theory construction uses the isotypic projection commutes monoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L46-L57

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_projection_commutes_monoid (htop : (⨆ mu, isoSub E mu) = ⊤) (e : (Fin n → ℤ) → Module.End K V)
    (he : ∀ mu, IsIsoProj E mu (e mu)) (mu : Fin n → ℤ) {u : Module.End K V} (hu : u ∈ Umon E) (x : V) :
    e mu (u x) = u (e mu x) := by sorry
