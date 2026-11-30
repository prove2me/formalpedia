-- Prove2me | Theorems.hex_a6.hex_6a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_X
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:25:11.013331+00:00
-- url     : https://prove2.me/theorems/a66a855d-9a05-4947-8bac-92f9bbb5b6be
-- title:
--   LB: ev R X
-- statement:
--   The LB construction uses the ev R X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/XAddOneMonic.lean#L201-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/XAddOneMonic.lean#L201-L204

import Mathlib
import Definitions.hex_bd.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_XAddOneMonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open PowerSeries
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ)
variable (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
include hlm
variable {F : Type} [CommRing F] [Algebra O F]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_X {x : F} (hx : Polynomial.aeval x (Zp (O := O) p m) = 0) :
    evR p m hlm hx PowerSeries.X = x := by sorry
