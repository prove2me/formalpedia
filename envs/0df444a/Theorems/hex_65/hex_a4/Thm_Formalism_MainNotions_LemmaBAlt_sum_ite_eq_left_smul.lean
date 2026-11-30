-- Prove2me | Theorems.hex_65.hex_a4.Thm_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_left_smul
-- name    : Formalism.MainNotions.LemmaBAlt.sum_ite_eq_left_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:21.265149+00:00
-- url     : https://prove2.me/theorems/65a4cb3c-7149-5289-9e3c-a2baab2599fb
-- title:
--   Lemma BAlt: sum ite eq left smul
-- statement:
--   The Lemma BAlt construction uses the sum ite eq left smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L626-L631
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L626-L631

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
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

theorem Formalism.MainNotions.LemmaBAlt.sum_ite_eq_left_smul {n : ℕ} {P F : Type*} [CommRing P] [AddCommGroup F] [Module P F] (x : Fin n → P) (a : Fin n)
    (A : Module.End P F) (K : F) : ∑ m, x m • ((if a = m then A else 0 : Module.End P F) K) = x a • A K := by sorry
