-- Prove2me | Theorems.hex_78.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_map_right_contraction
-- name    : Formalism.MainNotions.LemmaBAlt.map_right_contraction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:31.640735+00:00
-- url     : https://prove2.me/theorems/78bfc5f8-93a0-500f-b10b-15ed8b9331a2
-- title:
--   Lemma BAlt: map right contraction
-- statement:
--   The Lemma BAlt construction uses the map right contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L19-L21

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

theorem Formalism.MainNotions.LemmaBAlt.map_right_contraction (φ : P →+* Q) (x : Fin n → P) (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    φ (contrR x K J) = contrR (fun m => φ (x m)) (fun J => φ (K J)) J := by sorry
