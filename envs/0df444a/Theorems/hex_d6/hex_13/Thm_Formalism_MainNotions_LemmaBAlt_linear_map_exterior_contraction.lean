-- Prove2me | Theorems.hex_d6.hex_13.Thm_Formalism_MainNotions_LemmaBAlt_linear_map_exterior_contraction
-- name    : Formalism.MainNotions.LemmaBAlt.linear_map_exterior_contraction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:28.953141+00:00
-- url     : https://prove2.me/theorems/d6139017-03c6-5d48-9cdf-818663f667e9
-- title:
--   Lemma BAlt: linear map exterior contraction
-- statement:
--   The Lemma BAlt construction uses the linear map exterior contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L691-L697
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L691-L697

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
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.linear_map_exterior_contraction (D : MvPolynomial (Fin N × Fin n) R →ₗ[R] MvPolynomial (Fin N × Fin n) R) (m : Fin n)
    (K : Finset (Fin n) → MvPolynomial (Fin N × Fin n) R) (J : Finset (Fin n)) :
    D (exteriorContraction _ m K J) = exteriorContraction _ m (fun J => D (K J)) J := by sorry
