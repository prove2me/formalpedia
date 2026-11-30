-- Prove2me | Theorems.hex_8f.hex_b0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_subst
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:36:06.115164+00:00
-- url     : https://prove2.me/theorems/8fb01a05-36d7-42c7-b7e4-a06819d30b0d
-- title:
--   LB: ev R subst
-- statement:
--   The LB construction uses the ev R subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/XAddOneMonic.lean#L211-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/XAddOneMonic.lean#L211-L236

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

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_subst {x y : F} (hx : Polynomial.aeval x (Zp (O := O) p m) = 0)
    (hy : Polynomial.aeval y (Zp (O := O) p m) = 0) (u : PowerSeries O)
    (hu : PowerSeries.constantCoeff u = 0) (huy : evR p m hlm hx u = y) (f : PowerSeries O) :
    evR p m hlm hx (PowerSeries.subst u f) = evR p m hlm hy f := by sorry
