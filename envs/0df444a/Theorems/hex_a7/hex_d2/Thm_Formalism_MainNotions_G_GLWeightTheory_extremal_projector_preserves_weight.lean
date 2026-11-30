-- Prove2me | Theorems.hex_a7.hex_d2.Thm_Formalism_MainNotions_G_GLWeightTheory_extremal_projector_preserves_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.extremal_projector_preserves_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:40:49.340116+00:00
-- url     : https://prove2.me/theorems/a7d2ffd4-bf8b-522c-ad12-01f3d9dc5380
-- title:
--   GLWeight Theory: extremal projector preserves weight
-- statement:
--   The GLWeight Theory construction uses the extremal projector preserves weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L45-L51

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.extremal_projector_preserves_weight {E : GLOps n K V} (hs : OperatorsShiftWeightsByRoots E) (mu ν : Fin n → ℤ) (ord : List (Fin n × Fin n)) (T : ℕ)
    (x : V) (hx : x ∈ weightSp E ν) : pp E mu ord T x ∈ weightSp E ν := by sorry
