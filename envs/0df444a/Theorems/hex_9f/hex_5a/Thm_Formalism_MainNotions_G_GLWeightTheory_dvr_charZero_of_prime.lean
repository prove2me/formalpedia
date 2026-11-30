-- Prove2me | Theorems.hex_9f.hex_5a.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_charZero_of_prime
-- name    : Formalism.MainNotions.G.GLWeightTheory.dvr_charZero_of_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:14:49.742054+00:00
-- url     : https://prove2.me/theorems/9f5a3707-418e-4e88-8e3a-2f6776c01b71
-- title:
--   GLWeight Theory: dvr char Zero of prime
-- statement:
--   The GLWeight Theory construction uses the dvr char Zero of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L30-L39

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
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
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.dvr_charZero_of_prime (S : UniformizedDVR p O) (hp : p.Prime) : CharZero O := by sorry
