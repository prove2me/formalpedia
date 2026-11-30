-- Prove2me | Theorems.hex_6a.hex_e9.Thm_Formalism_MainNotions_G_GLWeightTheory_divided_power_shifts_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.divided_power_shifts_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:35:11.889129+00:00
-- url     : https://prove2.me/theorems/6ae9d5e0-b98e-5ca8-9154-5aeedde7cfd8
-- title:
--   GLWeight Theory: divided power shifts weight
-- statement:
--   The GLWeight Theory construction uses the divided power shifts weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorLatticeScaledMem.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorLatticeScaledMem.lean#L26-L30

import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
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

theorem Formalism.MainNotions.G.GLWeightTheory.divided_power_shifts_weight {E : GLOps n K V} (hs : OperatorsShiftWeightsByRoots E) (a b : Fin n) (ν : Fin n → ℤ) (k : ℕ) (x : V)
    (hx : x ∈ weightSp E ν) : divPowE E a b k x ∈ weightSp E (ν + (k : ℤ) • rootW a b) := by sorry
