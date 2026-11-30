-- Prove2me | Theorems.hex_a5.hex_d6.Thm_Formalism_MainNotions_LemmaBAlt_sg_top
-- name    : Formalism.MainNotions.LemmaBAlt.sg_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:54:45.920157+00:00
-- url     : https://prove2.me/theorems/a5d6e876-c8bc-5e6d-944e-7ec0018b028e
-- title:
--   Lemma BAlt: sg top
-- statement:
--   The Lemma BAlt construction uses the sg top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L112-L119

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

theorem Formalism.MainNotions.LemmaBAlt.sg_top (a : Fin k) (I : Finset (Fin k)) (hb : ∀ x ∈ I, x < a) : exteriorSign A (insert a I) a = 1 := by sorry
