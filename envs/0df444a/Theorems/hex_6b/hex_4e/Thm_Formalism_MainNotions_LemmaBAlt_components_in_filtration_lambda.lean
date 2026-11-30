-- Prove2me | Theorems.hex_6b.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_lambda
-- name    : Formalism.MainNotions.LemmaBAlt.components_in_filtration_lambda
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:53:45.735337+00:00
-- url     : https://prove2.me/theorems/6b4ef412-877d-4568-b13a-f2aa5fc869fb
-- title:
--   Lemma BAlt: components in filtration lambda
-- statement:
--   The Lemma BAlt construction uses the components in filtration lambda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L875-L886
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L875-L886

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
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)

theorem Formalism.MainNotions.LemmaBAlt.components_in_filtration_lambda {K : Finset (Fin n) → Q} (u v : Fin n → Q) (hu : ∀ m, u m ∈ Fl.F 0) (hv : ∀ m, v m ∈ Fl.F 0)
    {θ : Q} {a a' : ℤ} (hθ : θ ∈ Fl.F a) (ha : a' ≤ a) (h0 : a' ≤ 0) (h : ComponentsInFiltration Fl 0 K) :
    ComponentsInFiltration Fl a' (lambdaOperator u v θ K) := by sorry
