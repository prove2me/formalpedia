-- Prove2me | Theorems.hex_8b.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_map_exterior_one
-- name    : Formalism.MainNotions.LemmaBAlt.map_exterior_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:54:24.174564+00:00
-- url     : https://prove2.me/theorems/8b9ae8d2-fa79-4167-b784-84f92703e13e
-- title:
--   Lemma BAlt: map exterior one
-- statement:
--   The Lemma BAlt construction uses the map exterior one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L12-L13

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
variable {P Q : Type*} [CommRing P] [CommRing Q] {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.map_exterior_one (φ : P →+* Q) (J : Finset (Fin n)) : φ (extOne J) = extOne J := by sorry
