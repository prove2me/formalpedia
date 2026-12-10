-- Prove2me | Theorems.hex_a4.hex_65.Thm_Formalism_MainNotions_Proposition5Numerics_eq_bigM
-- name    : Formalism.MainNotions.Proposition5Numerics.eq_bigM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:40:48.537736+00:00
-- url     : https://prove2.me/theorems/a465e710-bb59-59d2-bcb7-3506b8181cf8
-- title:
--   Proposition5 Numerics: eq big M
-- statement:
--   The Proposition5 Numerics construction uses the eq big M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L145-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L145-L160

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {Fr p hk nL}

theorem Formalism.MainNotions.Proposition5Numerics.eq_bigM (hinj : Function.Injective fun x : TL J nL r => posOf n' (posTL Fr x))
    (rho : TL J nL r × Fin (r + K) → ℕ) (mo : TV n' (m + 1) →₀ ℕ)
    (hz : ∀ w, w ∉ Set.range (tvar Fr hk nL) → mo w = 0) (hlow : InLow Fr p hk nL rho mo) :
    mo = bigM Fr p hk nL rho (plMon Fr p hk nL mo) (noMon Fr p hk nL mo) := by sorry
