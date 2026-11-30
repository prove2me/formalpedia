-- Prove2me | Theorems.hex_73.hex_2d.Thm_Formalism_MainNotions_LemmaBAlt_lambda_eq_self_of_contraction_zero
-- name    : Formalism.MainNotions.LemmaBAlt.lambda_eq_self_of_contraction_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:51:03.752141+00:00
-- url     : https://prove2.me/theorems/732d6a54-8b57-5129-a774-b6c553d383c1
-- title:
--   Lemma BAlt: lambda eq self of contraction zero
-- statement:
--   The Lemma BAlt construction uses the lambda eq self of contraction zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L796-L798
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L796-L798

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
variable {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.lambda_eq_self_of_contraction_zero {P : Type*} [CommRing P] (u v : Fin n → P) (θ : P) {K : Finset (Fin n) → P}
    (h : totalContraction u K = 0) : lambdaOperator u v θ K = K := by sorry
