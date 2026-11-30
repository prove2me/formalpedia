-- Prove2me | Theorems.hex_a4.hex_31.Thm_Formalism_MainNotions_LemmaBAlt_LamL_single
-- name    : Formalism.MainNotions.LemmaBAlt.LamL_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:58:02.186759+00:00
-- url     : https://prove2.me/theorems/a431ad15-a894-54af-9163-2fd3355830a4
-- title:
--   Lemma BAlt: Lam L single
-- statement:
--   The Lemma BAlt construction uses the Lam L single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L176-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L176-L179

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

theorem Formalism.MainNotions.LemmaBAlt.LamL_single (m : Matrix (Fin k) (Fin k) A) (I : Finset (Fin k)) (c : A) :
    LamL m (Pi.single I c) = c • img m I := by sorry
