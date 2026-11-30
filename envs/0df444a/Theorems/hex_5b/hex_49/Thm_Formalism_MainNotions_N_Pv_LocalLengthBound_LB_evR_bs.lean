-- Prove2me | Theorems.hex_5b.hex_49.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_evR_bs
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_bs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:42.377254+00:00
-- url     : https://prove2.me/theorems/5b492b77-79d5-541d-a69c-abd4bf84a1ae
-- title:
--   LB: ev R bs
-- statement:
--   The LB construction uses the ev R bs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/EvAtPsIff.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/EvAtPsIff.lean#L17-L35

import Mathlib
import Definitions.hex_f1.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvAtApply
import Definitions.hex_bc.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvAtPsIff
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
  (p : ℕ) [Fact p.Prime] (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
  {F : Type} [Field F] [Algebra O F] [Algebra ℤ_[p] O] [IsDomain O] [CharZero O]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_bs (s : ℕ) {x : F} (hx : Polynomial.aeval x (Zp (O := O) p (s + 1)) = 0) (ζ : F)
    (hxζ : x = ζ - 1) (z : ℤ_[p]) :
    evR p (s + 1) hlm hx (PowerSeries.binomialSeries O z) =
      ζ ^ (PadicInt.toZModPow (s + 1) z).val := by sorry
