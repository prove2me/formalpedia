-- Prove2me | Theorems.hex_a8.hex_d6.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_congr
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:27.594516+00:00
-- url     : https://prove2.me/theorems/a8d60345-9e08-5739-8315-251025281493
-- title:
--   LB: ev R congr
-- statement:
--   The LB construction uses the ev R congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/EvROnePow.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/EvROnePow.lean#L21-L25

import Mathlib
import Definitions.hex_6b.hex_77.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasics
import Definitions.hex_e9.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvROnePow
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.N.Ln03
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ) (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
  {F : Type} [Field F] [Algebra O F]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_congr {x x' : F} (hx : Polynomial.aeval x (Zp (O := O) p m) = 0)
    (hx' : Polynomial.aeval x' (Zp (O := O) p m) = 0) (h : x = x') (f : PowerSeries O) :
    evR p m hlm hx f = evR p m hlm hx' f := by sorry
