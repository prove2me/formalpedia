-- Prove2me | Theorems.hex_5f.hex_d4.Thm_Formalism_MainNotions_LemmaBAlt_wedge_lambda_intertwine
-- name    : Formalism.MainNotions.LemmaBAlt.wedge_lambda_intertwine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:17:45.024833+00:00
-- url     : https://prove2.me/theorems/5fd41849-8f2c-5834-9b2c-24d5853cbf21
-- title:
--   Lemma BAlt: wedge lambda intertwine
-- statement:
--   The Lemma BAlt construction uses the wedge lambda intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L506-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L506-L509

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

theorem Formalism.MainNotions.LemmaBAlt.wedge_lambda_intertwine (u v : Fin n → P) (θ : P) (x : Fin n → P) (K : Finset (Fin n) → P) :
    wedgeR (fun m => x m + (θ - 1) * v m * ∑ b, u b * x b) (lambdaOperator u v θ K) = lambdaOperator u v θ (wedgeR x K) := by sorry
