-- Prove2me | Theorems.hex_69.hex_14.Thm_Formalism_MainNotions_G_GLWeightTheory_divisor_supported_of_supported
-- name    : Formalism.MainNotions.G.GLWeightTheory.divisor_supported_of_supported
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:02.817838+00:00
-- url     : https://prove2.me/theorems/6914b3b9-2e0f-5540-b2ef-6b2341c4794f
-- title:
--   GLWeight Theory: divisor supported of supported
-- statement:
--   The GLWeight Theory construction uses the divisor supported of supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/AlgHomFixesSupportedPolynomials.lean#L18-L37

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

theorem Formalism.MainNotions.G.GLWeightTheory.divisor_supported_of_supported {R σ : Type*} [CommRing R] [IsDomain R] {s : Set σ} {f q : MvPolynomial σ R}
    (hf : f ≠ 0) (hs : f ∈ supported R s) (hq : q ∣ f) : q ∈ supported R s := by sorry
