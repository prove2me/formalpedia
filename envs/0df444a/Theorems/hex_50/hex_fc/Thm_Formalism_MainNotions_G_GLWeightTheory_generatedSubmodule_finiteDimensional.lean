-- Prove2me | Theorems.hex_50.hex_fc.Thm_Formalism_MainNotions_G_GLWeightTheory_generatedSubmodule_finiteDimensional
-- name    : Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_finiteDimensional
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:40:18.764115+00:00
-- url     : https://prove2.me/theorems/50fc682e-a89c-4f2d-91ef-3df345d7a813
-- title:
--   GLWeight Theory: generated Submodule finite Dimensional
-- statement:
--   The GLWeight Theory construction uses the generated Submodule finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L189-L192

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)

theorem Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_finiteDimensional (hFin : PolynomialLocallyFinite) (G : MvPolynomial (ι × Fin n) R) :
    FiniteDimensional R (generatedSubmodule (glOps R n LL S) G) := by sorry
