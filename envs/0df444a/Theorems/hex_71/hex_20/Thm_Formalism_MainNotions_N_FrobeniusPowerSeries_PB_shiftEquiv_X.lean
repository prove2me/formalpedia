-- Prove2me | Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_shiftEquiv_X
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PB.shiftEquiv_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:22:04.013734+00:00
-- url     : https://prove2.me/theorems/7120c078-db3d-5275-adac-f71af1eba96b
-- title:
--   PB: shift Equiv X
-- statement:
--   The PB construction uses the shift Equiv X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffSubstAlgHom.lean#L290-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffSubstAlgHom.lean#L290-L293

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
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable (t : O) (ht : t ∈ IsLocalRing.maximalIdeal O)
include ht

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PB.shiftEquiv_X : shiftEquiv t ht X = X + C t := by sorry
