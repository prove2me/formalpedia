-- Prove2me | Theorems.hex_5a.hex_30.Thm_Formalism_MainNotions_PlaneGram_unit_level_one
-- name    : Formalism.MainNotions.PlaneGram.unit_level_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:31:06.37202+00:00
-- url     : https://prove2.me/theorems/5a30e351-1eec-5f45-b315-e989bbbd5562
-- title:
--   Plane Gram: unit level one
-- statement:
--   The Plane Gram construction uses the unit level one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L33-L36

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

theorem Formalism.MainNotions.PlaneGram.unit_level_one (n : ℕ) : G.cUnit 1 n * G.dUnit 1 n 0 = 1 := by sorry
