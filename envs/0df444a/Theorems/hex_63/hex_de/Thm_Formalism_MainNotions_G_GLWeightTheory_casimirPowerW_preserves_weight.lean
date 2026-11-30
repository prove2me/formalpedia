-- Prove2me | Theorems.hex_63.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_preserves_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_preserves_weight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:57.490134+00:00
-- url     : https://prove2.me/theorems/63def770-612a-4d73-8d93-c322aeae12a2
-- title:
--   GLWeight Theory: casimir Power W preserves weight
-- statement:
--   The GLWeight Theory construction uses the casimir Power W preserves weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L76-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L76-L91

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

theorem Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_preserves_weight {E : GLOps n K V} (hs : OperatorsShiftWeightsByRoots E) (c : Fin n) (s : Finset (Fin n)) (q : ℕ) :
    ∀ (ν : Fin n → ℤ) (y : V), y ∈ weightSp E ν → casimirPower E c s q y ∈ weightSp E ν := by sorry
