-- Prove2me | Theorems.hex_b9.hex_69.Thm_Formalism_MainNotions_LemmaBAlt_lambda_contraction_conjugate
-- name    : Formalism.MainNotions.LemmaBAlt.lambda_contraction_conjugate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:15:35.965137+00:00
-- url     : https://prove2.me/theorems/b969fad3-8033-5a0b-9612-79e6d80e4a87
-- title:
--   Lemma BAlt: lambda contraction conjugate
-- statement:
--   The Lemma BAlt construction uses the lambda contraction conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L470-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L470-L484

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

theorem Formalism.MainNotions.LemmaBAlt.lambda_contraction_conjugate (u v : Fin n → P) (θ θ' : P) (hθ : θ * θ' = 1) (hd : ∑ m, u m * v m = 1) (b : Fin n) :
    lambdaOperator u v θ * exteriorContraction P b = (exteriorContraction P b + ((θ' - 1) * v b) • totalContraction u) * lambdaOperator u v θ := by sorry
