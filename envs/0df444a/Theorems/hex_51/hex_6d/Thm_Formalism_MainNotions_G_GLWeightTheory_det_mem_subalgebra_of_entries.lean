-- Prove2me | Theorems.hex_51.hex_6d.Thm_Formalism_MainNotions_G_GLWeightTheory_det_mem_subalgebra_of_entries
-- name    : Formalism.MainNotions.G.GLWeightTheory.det_mem_subalgebra_of_entries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:36:08.047429+00:00
-- url     : https://prove2.me/theorems/516db7b1-b5e3-5df0-9412-c67b52d2a7dc
-- title:
--   GLWeight Theory: det mem subalgebra of entries
-- statement:
--   The GLWeight Theory construction uses the det mem subalgebra of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L11-L16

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

theorem Formalism.MainNotions.G.GLWeightTheory.det_mem_subalgebra_of_entries {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] (T : Subalgebra R P) {n : ℕ}
    (N : Matrix (Fin n) (Fin n) P) (h : ∀ i j, N i j ∈ T) : N.det ∈ T := by sorry
