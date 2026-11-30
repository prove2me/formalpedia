-- Prove2me | Theorems.hex_a3.hex_4e.Thm_Formalism_MainNotions_PlaneGram_vQ_rat_ge
-- name    : Formalism.MainNotions.PlaneGram.vQ_rat_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:18.530207+00:00
-- url     : https://prove2.me/theorems/a34e2209-30cd-538e-9b6e-7e98a2c4663d
-- title:
--   Plane Gram: v Q rat ge
-- statement:
--   The Plane Gram construction uses the v Q rat ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L13-L17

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

theorem Formalism.MainNotions.PlaneGram.vQ_rat_ge (hp : p.Prime) (S : G.UniformizedDVR p O) (x : ℚ) (c : ℕ) (h : CovariantDegrees.PadicGe p x c) :
    ((c : ℕ) : WithTop ℚ) ≤ vQ p S ((x : ℚ) : G.KK O) := by sorry
