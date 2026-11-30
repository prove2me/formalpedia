-- Prove2me | Theorems.hex_b0.hex_b6.Thm_Formalism_MainNotions_PlaneGram_brPROJ
-- name    : Formalism.MainNotions.PlaneGram.brPROJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:44:57.453916+00:00
-- url     : https://prove2.me/theorems/b0b67019-028c-5108-a7e0-64b40f29f50e
-- title:
--   Plane Gram: br PROJ
-- statement:
--   The Plane Gram construction uses the br PROJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L275-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L275-L337

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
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
open Formalism.MainNotions.G
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.PlaneGram.brPROJ (S0 : UniformizedDVR p O) [CharZero (KK O)] (h4 : Formalism.MainNotions.PlaneGramData.FockProjectorAtRing p O) :
    PROJ (KK O) (vQ p S0) p 1 := by sorry
