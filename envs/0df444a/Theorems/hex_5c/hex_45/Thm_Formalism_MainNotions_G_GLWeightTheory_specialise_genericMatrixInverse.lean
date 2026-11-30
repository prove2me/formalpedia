-- Prove2me | Theorems.hex_5c.hex_45.Thm_Formalism_MainNotions_G_GLWeightTheory_specialise_genericMatrixInverse
-- name    : Formalism.MainNotions.G.GLWeightTheory.specialise_genericMatrixInverse
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:42.979772+00:00
-- url     : https://prove2.me/theorems/5c45c6d2-5191-453f-914a-3e0ee79895ee
-- title:
--   GLWeight Theory: specialise generic Matrix Inverse
-- statement:
--   The GLWeight Theory construction uses the specialise generic Matrix Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SpecialiseGenericMatrixInverse.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SpecialiseGenericMatrixInverse.lean#L64-L77

import Definitions.hex_d6.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedModuleWeightLemmaOfInterfaces
import Definitions.hex_63.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SpecialiseGenericMatrixInverse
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

theorem Formalism.MainNotions.G.GLWeightTheory.specialise_genericMatrixInverse {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [CommRing K] (φ : R →+* K)
    {g0 g0inv : Matrix (Fin n) (Fin n) K} (h : g0 * g0inv = 1) :
    (genericMatrixInverse R n).map (mul_sp φ g0 g0inv h) = g0inv := by sorry
