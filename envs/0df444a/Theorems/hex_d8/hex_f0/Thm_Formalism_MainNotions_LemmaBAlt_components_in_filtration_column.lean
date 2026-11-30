-- Prove2me | Theorems.hex_d8.hex_f0.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_column
-- name    : Formalism.MainNotions.LemmaBAlt.components_in_filtration_column
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:51:25.008259+00:00
-- url     : https://prove2.me/theorems/d8f0e2c8-4128-5c09-8b4b-a77bddaf4658
-- title:
--   Lemma BAlt: components in filtration column
-- statement:
--   The Lemma BAlt construction uses the components in filtration column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L865-L873
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L865-L873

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

theorem Formalism.MainNotions.LemmaBAlt.components_in_filtration_column {s : ℤ} {K : Finset (Fin n) → Q} (x : Fin n → Q) (hx : ∀ m, x m ∈ Fl.F 0)
    (h : ComponentsInFiltration Fl s K) (c : ℤ) (hP hN : ℕ) : ComponentsInFiltration Fl s (colStep c hP hN x K) := by sorry
