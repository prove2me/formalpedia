-- Prove2me | Theorems.hex_71.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_cofactor_det_eq_cleared_det
-- name    : Formalism.MainNotions.G.GLWeightTheory.cofactor_det_eq_cleared_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:31:03.321055+00:00
-- url     : https://prove2.me/theorems/71e22277-efc4-52bf-b3b9-65f89fbe17f5
-- title:
--   GLWeight Theory: cofactor det eq cleared det
-- statement:
--   The GLWeight Theory construction uses the cofactor det eq cleared det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L60-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L60-L73

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_80.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_AlgHomFixesSupportedPolynomials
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

theorem Formalism.MainNotions.G.GLWeightTheory.cofactor_det_eq_cleared_det (R : Type) [CommRing R] {ι : Type} {r : ℕ} [NeZero r] (A : Fin r → ι) (a : Fin r) :
    (cofactorMatrix R A a).det = (cofactorMatrixColumnCleared R A a).det := by sorry
