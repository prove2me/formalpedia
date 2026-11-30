-- Prove2me | Theorems.hex_50.hex_a8.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_comm_diagonal_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_comm_diagonal_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:34:22.945898+00:00
-- url     : https://prove2.me/theorems/50a828fd-6eb8-5495-b76e-c99fcfe9f9cb
-- title:
--   GLWeight Theory: casimir Power W comm diagonal apply
-- statement:
--   The GLWeight Theory construction uses the casimir Power W comm diagonal apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L155-L157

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

theorem Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_comm_diagonal_apply {E : GLOps n K V} (hE : IsGLRep E) (c : Fin n) (q : ℕ) (y : V) :
    E c c (casimirPower E c (Iio c) q y) = casimirPower E c (Iio c) q (E c c y) := by sorry
