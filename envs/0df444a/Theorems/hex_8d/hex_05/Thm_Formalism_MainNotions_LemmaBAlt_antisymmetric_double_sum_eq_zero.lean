-- Prove2me | Theorems.hex_8d.hex_05.Thm_Formalism_MainNotions_LemmaBAlt_antisymmetric_double_sum_eq_zero
-- name    : Formalism.MainNotions.LemmaBAlt.antisymmetric_double_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:49:57.083236+00:00
-- url     : https://prove2.me/theorems/8d05a8ef-5e63-50fb-bfb6-45054a955534
-- title:
--   Lemma BAlt: antisymmetric double sum eq zero
-- statement:
--   The Lemma BAlt construction uses the antisymmetric double sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L418-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L418-L428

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

theorem Formalism.MainNotions.LemmaBAlt.antisymmetric_double_sum_eq_zero {A : Type*} [AddCommGroup A] (f : Fin n → Fin n → A) (h0 : ∀ a, f a a = 0)
    (h : ∀ a b, f a b = -f b a) : ∑ a, ∑ b, f a b = 0 := by sorry
