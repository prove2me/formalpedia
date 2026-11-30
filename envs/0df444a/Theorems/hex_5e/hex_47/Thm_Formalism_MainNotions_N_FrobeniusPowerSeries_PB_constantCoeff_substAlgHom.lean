-- Prove2me | Theorems.hex_5e.hex_47.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_constantCoeff_substAlgHom
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PB.constantCoeff_substAlgHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:43:39.670879+00:00
-- url     : https://prove2.me/theorems/5e47e420-f79f-4772-8ef9-2089f07c0f1e
-- title:
--   PB: constant Coeff subst Alg Hom
-- statement:
--   The PB construction uses the constant Coeff subst Alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffSubstAlgHom.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffSubstAlgHom.lean#L124-L130

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PB.constantCoeff_substAlgHom {R : Type*} [CommRing R] {a : R⟦X⟧} (ha0 : constantCoeff a = 0)
    (F : R⟦X⟧) :
    constantCoeff ((substAlgHom (HasSubst.of_constantCoeff_zero' ha0) : R⟦X⟧ →ₐ[R] R⟦X⟧) F) =
      constantCoeff F := by sorry
