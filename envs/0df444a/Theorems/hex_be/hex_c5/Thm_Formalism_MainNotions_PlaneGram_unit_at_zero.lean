-- Prove2me | Theorems.hex_be.hex_c5.Thm_Formalism_MainNotions_PlaneGram_unit_at_zero
-- name    : Formalism.MainNotions.PlaneGram.unit_at_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:31:26.161273+00:00
-- url     : https://prove2.me/theorems/bec5af77-049d-5ee9-a897-211213adcf6d
-- title:
--   Plane Gram: unit at zero
-- statement:
--   The Plane Gram construction uses the unit at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L38-L40

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_76.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_UnitLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]

theorem Formalism.MainNotions.PlaneGram.unit_at_zero (P : ℕ) : G.cUnit P 0 * G.dUnit P 0 0 = 1 := by sorry
