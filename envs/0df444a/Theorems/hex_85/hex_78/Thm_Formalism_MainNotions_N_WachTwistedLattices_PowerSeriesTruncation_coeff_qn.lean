-- Prove2me | Theorems.hex_85.hex_78.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_coeff_qn
-- name    : Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.coeff_qn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:38:51.057998+00:00
-- url     : https://prove2.me/theorems/857806ba-5c98-4af3-b66a-133b91629ca5
-- title:
--   Power Series Truncation: coeff qn
-- statement:
--   The Power Series Truncation construction uses the coeff qn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L108-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L108-L122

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

theorem Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.coeff_qn {Y Z : PowerSeries O} (hY : constantCoeff Y = 0) (hZ : constantCoeff Z = 0)
    {n j : ℕ} (h : j + 1 < n) : coeff j (qn Y Z n) = 0 := by sorry
