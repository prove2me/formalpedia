-- Prove2me | Theorems.hex_c2.hex_36.Thm_Formalism_MainNotions_LemmaBAlt_contraction_lambda_intertwine
-- name    : Formalism.MainNotions.LemmaBAlt.contraction_lambda_intertwine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:20.847861+00:00
-- url     : https://prove2.me/theorems/c2360b19-70e1-5ffc-a92b-5baab02c97c8
-- title:
--   Lemma BAlt: contraction lambda intertwine
-- statement:
--   The Lemma BAlt construction uses the contraction lambda intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L511-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L511-L515

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.contraction_lambda_intertwine (u v : Fin n → P) (θ θ' : P) (hθ : θ * θ' = 1) (hd : ∑ m, u m * v m = 1) (x : Fin n → P)
    (K : Finset (Fin n) → P) :
    contrR (fun m => x m + (θ' - 1) * u m * ∑ b, v b * x b) (lambdaOperator u v θ K) = lambdaOperator u v θ (contrR x K) := by sorry
