-- Prove2me | Theorems.hex_83.hex_ac.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_subst_sub_subst_dvd
-- name    : Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.subst_sub_subst_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:34:36.801224+00:00
-- url     : https://prove2.me/theorems/83ac6d84-8d12-5ef4-88fc-e29e75ceb9dc
-- title:
--   Power Series Truncation: subst sub subst dvd
-- statement:
--   The Power Series Truncation construction uses the subst sub subst dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L124-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L124-L159

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]

theorem Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.subst_sub_subst_dvd {Y Z : PowerSeries O} (hY : constantCoeff Y = 0)
    (hZ : constantCoeff Z = 0) (a : PowerSeries O) : (Y - Z) ∣ a.subst Y - a.subst Z := by sorry
