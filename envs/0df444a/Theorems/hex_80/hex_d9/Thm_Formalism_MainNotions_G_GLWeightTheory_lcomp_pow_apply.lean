-- Prove2me | Theorems.hex_80.hex_d9.Thm_Formalism_MainNotions_G_GLWeightTheory_lcomp_pow_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.lcomp_pow_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:54.592299+00:00
-- url     : https://prove2.me/theorems/80d9fd85-2e7b-5aee-a482-0557b67ae00c
-- title:
--   GLWeight Theory: lcomp pow apply
-- statement:
--   The GLWeight Theory construction uses the lcomp pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionPreservesLattice.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionPreservesLattice.lean#L24-L32

import Definitions.hex_0b.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsClearDenominators
import Definitions.hex_a0.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionPreservesLattice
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
variable {n : ℕ} {K : Type} [Field K] {L W : Type} [AddCommGroup L] [Module K L] [AddCommGroup W] [Module K W]

theorem Formalism.MainNotions.G.GLWeightTheory.lcomp_pow_apply (Y : Module.End K L) (j : ℕ) (f : L →ₗ[K] W) :
    ((LinearMap.lcomp K W Y) ^ j) f = f ∘ₗ (Y ^ j) := by sorry
