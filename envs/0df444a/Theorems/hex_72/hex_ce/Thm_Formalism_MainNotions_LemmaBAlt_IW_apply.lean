-- Prove2me | Theorems.hex_72.hex_ce.Thm_Formalism_MainNotions_LemmaBAlt_IW_apply
-- name    : Formalism.MainNotions.LemmaBAlt.IW_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:14:14.702169+00:00
-- url     : https://prove2.me/theorems/72ce8922-d4bb-5c90-98d0-76ccb3a23ea3
-- title:
--   Lemma BAlt: IW apply
-- statement:
--   The Lemma BAlt construction uses the IW apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L71-L76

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

theorem Formalism.MainNotions.LemmaBAlt.IW_apply (x y : Fin k → A) (v : Finset (Fin k) → A) :
    Iop y (Wop x v) = (∑ a, x a * y a) • v - Wop x (Iop y v) := by sorry
