-- Prove2me | Theorems.hex_b5.hex_cb.Thm_Formalism_MainNotions_LemmaBAlt_divided_power_target_ne_source
-- name    : Formalism.MainNotions.LemmaBAlt.divided_power_target_ne_source
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:14:56.732065+00:00
-- url     : https://prove2.me/theorems/b5cb8844-e3f3-587a-8e96-56bda149d685
-- title:
--   Lemma BAlt: divided power target ne source
-- statement:
--   The Lemma BAlt construction uses the divided power target ne source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L294-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L294-L302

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

theorem Formalism.MainNotions.LemmaBAlt.divided_power_target_ne_source (LL : Letters ι) (a b : Fin n) (hab : a ≠ b) (l l' : ι) :
    dividedPowerTarget LL a b l' ≠ dividedPowerSource LL a b l := by sorry
