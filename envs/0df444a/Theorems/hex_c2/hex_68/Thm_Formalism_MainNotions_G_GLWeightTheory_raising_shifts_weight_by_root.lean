-- Prove2me | Theorems.hex_c2.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_raising_shifts_weight_by_root
-- name    : Formalism.MainNotions.G.GLWeightTheory.raising_shifts_weight_by_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:41.485071+00:00
-- url     : https://prove2.me/theorems/c2681cda-53c3-4b2a-905b-34cc8356bdbc
-- title:
--   GLWeight Theory: raising shifts weight by root
-- statement:
--   The GLWeight Theory construction uses the raising shifts weight by root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L197-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L197-L222

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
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
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
omit [CharZero K]

theorem Formalism.MainNotions.G.GLWeightTheory.raising_shifts_weight_by_root (E : GLOps n K V)
    (hrel : ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0))
    {a b : Fin n} (hab : a ≠ b) {mu : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E mu) :
    E a b x ∈ weightSp E (mu + rootW a b) := by sorry
