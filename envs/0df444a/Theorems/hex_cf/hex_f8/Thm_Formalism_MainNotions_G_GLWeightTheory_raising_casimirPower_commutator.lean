-- Prove2me | Theorems.hex_cf.hex_f8.Thm_Formalism_MainNotions_G_GLWeightTheory_raising_casimirPower_commutator
-- name    : Formalism.MainNotions.G.GLWeightTheory.raising_casimirPower_commutator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:44.03426+00:00
-- url     : https://prove2.me/theorems/cff84d23-5275-5ed4-a304-00bf51eb6189
-- title:
--   GLWeight Theory: raising casimir Power commutator
-- statement:
--   The GLWeight Theory construction uses the raising casimir Power commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L159-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L159-L200

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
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

theorem Formalism.MainNotions.G.GLWeightTheory.raising_casimirPower_commutator {E : GLOps n K V} (hE : IsGLRep E) (c j : Fin n) (hj : j < c) (q : ℕ) :
    ∀ (s : ℕ) (y : V), ProjectorRecursionProperty E c s y →
      E j c (casimirPower E c (Iio c) q y) = casimirPower E c (Iio c) q (E j c y) +
        ((q : K) * (2 * (s : K) + (c.val : K) + (q : K))) • casimirPower E c (Iio c) (q - 1) (E j c y) := by sorry
