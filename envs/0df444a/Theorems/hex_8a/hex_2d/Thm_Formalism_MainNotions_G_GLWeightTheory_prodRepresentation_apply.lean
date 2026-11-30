-- Prove2me | Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:24.398052+00:00
-- url     : https://prove2.me/theorems/8a2d7886-8ff0-5e13-997b-08ccbc7e4963
-- title:
--   GLWeight Theory: prod Representation apply
-- statement:
--   The GLWeight Theory construction uses the prod Representation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L16-L17

import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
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
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply (E : GLOps n K V) (E' : GLOps n K V') (a b : Fin n) (z : V × V') :
    prodRepresentation E E' a b z = (E a b z.1, E' a b z.2) := by sorry

attribute [defeq] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
