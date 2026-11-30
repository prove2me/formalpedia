-- Prove2me | Theorems.hex_d8.hex_63.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_exists_weierstrass_substitution
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.exists_weierstrass_substitution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:13.274633+00:00
-- url     : https://prove2.me/theorems/d86338bb-8125-47f9-8180-412db392919f
-- title:
--   Frobenius Power Series: exists weierstrass substitution
-- statement:
--   The Frobenius Power Series construction uses the exists weierstrass substitution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/QuotientDistinguishedTorsionFree.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/QuotientDistinguishedTorsionFree.lean#L17-L24

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.exists_weierstrass_substitution (g : O⟦X⟧) (hg : IsDist g) (hD : 1 ≤ wdeg g) :
    ∃ h : O⟦X⟧ →ₐ[O] O⟦X⟧, h X = g ∧ Function.Injective h ∧
      ∀ f : O⟦X⟧, ∃! c : Fin (wdeg g) → O⟦X⟧, f = ∑ i : Fin (wdeg g), X ^ (i : ℕ) * h (c i) := by sorry
