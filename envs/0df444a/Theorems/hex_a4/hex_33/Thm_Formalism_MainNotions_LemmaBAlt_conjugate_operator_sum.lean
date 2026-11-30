-- Prove2me | Theorems.hex_a4.hex_33.Thm_Formalism_MainNotions_LemmaBAlt_conjugate_operator_sum
-- name    : Formalism.MainNotions.LemmaBAlt.conjugate_operator_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:51:25.943908+00:00
-- url     : https://prove2.me/theorems/a4330ae8-1cdd-5339-a157-735f26bf91bb
-- title:
--   Lemma BAlt: conjugate operator sum
-- statement:
--   The Lemma BAlt construction uses the conjugate operator sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L486-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L486-L504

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

theorem Formalism.MainNotions.LemmaBAlt.conjugate_operator_sum {Q F : Type*} [CommRing Q] [AddCommGroup F] [Module Q F] (o : Fin n → Module.End Q F)
    (Lm : Module.End Q F) (al be : Fin n → Q) (τ : Q)
    (hI : ∀ b, Lm * o b = (o b + (τ * al b) • ∑ m, be m • o m) * Lm) (x : Fin n → Q) (K : F) :
    ∑ m, (x m + τ * be m * ∑ b, al b * x b) • o m (Lm K) = Lm (∑ b, x b • o b K) := by sorry
