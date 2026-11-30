-- Prove2me | Theorems.hex_62.hex_61.Thm_Formalism_MainNotions_LemmaBAlt_Wop_vecMul
-- name    : Formalism.MainNotions.LemmaBAlt.Wop_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:40.561685+00:00
-- url     : https://prove2.me/theorems/6261d33c-903a-5723-bbba-3db0d6112179
-- title:
--   Lemma BAlt: Wop vec Mul
-- statement:
--   The Lemma BAlt construction uses the Wop vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L78-L81

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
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
variable {k : ℕ} {A : Type*} [CommRing A]

theorem Formalism.MainNotions.LemmaBAlt.Wop_vecMul (x : Fin k → A) (m : Matrix (Fin k) (Fin k) A) :
    Wop (Matrix.vecMul x m) = ∑ a, x a • Wop (m a) := by sorry
