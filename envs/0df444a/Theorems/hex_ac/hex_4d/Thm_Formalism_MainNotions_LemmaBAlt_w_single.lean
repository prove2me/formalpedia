-- Prove2me | Theorems.hex_ac.hex_4d.Thm_Formalism_MainNotions_LemmaBAlt_w_single
-- name    : Formalism.MainNotions.LemmaBAlt.w_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:52:53.016056+00:00
-- url     : https://prove2.me/theorems/ac4d93b6-3f2e-56e5-96b7-a7f908322cd7
-- title:
--   Lemma BAlt: w single
-- statement:
--   The Lemma BAlt construction uses the w single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L181-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L181-L199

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

theorem Formalism.MainNotions.LemmaBAlt.w_single (a : Fin k) (I : Finset (Fin k)) (c : A) :
    exteriorWedge A a (Pi.single I c) = if a ∈ I then 0 else Pi.single (insert a I) (exteriorSign A (insert a I) a * c) := by sorry
