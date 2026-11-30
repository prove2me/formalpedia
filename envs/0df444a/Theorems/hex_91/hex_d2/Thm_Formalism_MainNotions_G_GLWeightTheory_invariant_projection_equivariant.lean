-- Prove2me | Theorems.hex_91.hex_d2.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_equivariant
-- name    : Formalism.MainNotions.G.GLWeightTheory.invariant_projection_equivariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:27:57.067488+00:00
-- url     : https://prove2.me/theorems/91d29193-2c9b-5405-a724-70b1f86d281a
-- title:
--   GLWeight Theory: invariant projection equivariant
-- statement:
--   The GLWeight Theory construction uses the invariant projection equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SchurInvariantProjectionTrace.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SchurInvariantProjectionTrace.lean#L81-L89

import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
import Definitions.hex_f0.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SchurInvariantProjectionTrace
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

theorem Formalism.MainNotions.G.GLWeightTheory.invariant_projection_equivariant (D : Formalism.BasicNotions.D7) (h2 : adm2 D) {n : ℕ} {K V V' : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    (E : GLOps n K V) (E' : GLOps n K V') (hE : IsGLRep E) (hE' : IsGLRep E')
    (P : Module.End K (V →ₗ[K] V')) (hP : IsInvProj (homRepresentation E E') P) (g : V →ₗ[K] V') : IsEquivariantMap E E' (P g) := by sorry
