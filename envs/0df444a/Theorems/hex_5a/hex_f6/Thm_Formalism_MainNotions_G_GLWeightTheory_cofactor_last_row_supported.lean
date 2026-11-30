-- Prove2me | Theorems.hex_5a.hex_f6.Thm_Formalism_MainNotions_G_GLWeightTheory_cofactor_last_row_supported
-- name    : Formalism.MainNotions.G.GLWeightTheory.cofactor_last_row_supported
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:14.74164+00:00
-- url     : https://prove2.me/theorems/5af68464-34b2-5b53-b975-e1dafbf594e2
-- title:
--   GLWeight Theory: cofactor last row supported
-- statement:
--   The GLWeight Theory construction uses the cofactor last row supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L78-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L78-L89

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

theorem Formalism.MainNotions.G.GLWeightTheory.cofactor_last_row_supported (R : Type) [CommRing R] {ι : Type} {r : ℕ} [NeZero r] (A : Fin r → ι) (a : Fin r) :
    (matA R A).adjugate a (lastIdx r) ∈ supported R (cofactorVariables A a) := by sorry
