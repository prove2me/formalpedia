-- Prove2me | Theorems.hex_d8.hex_bd.Thm_Formalism_MainNotions_LemmaBAlt_divided_power_sum_zero
-- name    : Formalism.MainNotions.LemmaBAlt.divided_power_sum_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:23.1282+00:00
-- url     : https://prove2.me/theorems/d8bd3ab4-044c-5d11-8ab7-ca4c57bef502
-- title:
--   Lemma BAlt: divided power sum zero
-- statement:
--   The Lemma BAlt construction uses the divided power sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L273-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L273-L275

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
variable {R : Type*} [CommRing R] {σ ι : Type*} [DecidableEq ι]

theorem Formalism.MainNotions.LemmaBAlt.divided_power_sum_zero (sg : ι → R) (src dst : ι → σ) (s : Finset ι) (m : σ →₀ ℕ) :
    dividedPowerSum sg src dst s 0 m = monomial m 1 := by sorry
