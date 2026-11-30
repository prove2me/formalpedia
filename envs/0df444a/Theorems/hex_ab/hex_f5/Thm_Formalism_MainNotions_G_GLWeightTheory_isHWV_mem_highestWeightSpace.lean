-- Prove2me | Theorems.hex_ab.hex_f5.Thm_Formalism_MainNotions_G_GLWeightTheory_isHWV_mem_highestWeightSpace
-- name    : Formalism.MainNotions.G.GLWeightTheory.isHWV_mem_highestWeightSpace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:24.035234+00:00
-- url     : https://prove2.me/theorems/abf5214e-26d6-5055-bcde-c6d264bd2355
-- title:
--   GLWeight Theory: is HWV mem highest Weight Space
-- statement:
--   The GLWeight Theory construction uses the is HWV mem highest Weight Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesStable.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesStable.lean#L99-L102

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

theorem Formalism.MainNotions.G.GLWeightTheory.isHWV_mem_highestWeightSpace (E : GLOps n K V) (lam : Fin n → ℤ) (v : V) (hv : IsHWV E lam v) : v ∈ highestWeightVectors E lam := by sorry
