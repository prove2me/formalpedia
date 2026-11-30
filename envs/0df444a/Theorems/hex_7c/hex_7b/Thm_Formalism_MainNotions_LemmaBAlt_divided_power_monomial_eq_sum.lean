-- Prove2me | Theorems.hex_7c.hex_7b.Thm_Formalism_MainNotions_LemmaBAlt_divided_power_monomial_eq_sum
-- name    : Formalism.MainNotions.LemmaBAlt.divided_power_monomial_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:50.794052+00:00
-- url     : https://prove2.me/theorems/7c7ba66b-80e2-5c61-b37d-bd817e247a01
-- title:
--   Lemma BAlt: divided power monomial eq sum
-- statement:
--   The Lemma BAlt construction uses the divided power monomial eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L316-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L316-L335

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
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
open Classical

theorem Formalism.MainNotions.LemmaBAlt.divided_power_monomial_eq_sum (LL : Letters ι) (S : Set ι) (a b : Fin n) (k : ℕ) (m : ι × Fin n →₀ ℕ) :
    divPowMono R LL S a b k m =
      dividedPowerSum (dividedPowerSign R LL) (dividedPowerSource LL a b) (dividedPowerTarget LL a b) (Finset.univ.filter (· ∈ S)) k m := by sorry
