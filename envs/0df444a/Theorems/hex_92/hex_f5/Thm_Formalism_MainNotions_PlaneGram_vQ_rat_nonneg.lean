-- Prove2me | Theorems.hex_92.hex_f5.Thm_Formalism_MainNotions_PlaneGram_vQ_rat_nonneg
-- name    : Formalism.MainNotions.PlaneGram.vQ_rat_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:30:59.106503+00:00
-- url     : https://prove2.me/theorems/92f532da-092f-54f8-8cd9-cb482e2a3f64
-- title:
--   Plane Gram: v Q rat nonneg
-- statement:
--   The Plane Gram construction uses the v Q rat nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L19-L22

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

theorem Formalism.MainNotions.PlaneGram.vQ_rat_nonneg (hp : p.Prime) (S : G.UniformizedDVR p O) (x : ℚ) (h : CovariantDegrees.PadicGe p x 0) :
    0 ≤ vQ p S ((x : ℚ) : G.KK O) := by sorry
