-- Prove2me | Theorems.hex_d6.hex_1e.Thm_Formalism_MainNotions_Proposition5Numerics_expFact_bigM_Q
-- name    : Formalism.MainNotions.Proposition5Numerics.expFact_bigM_Q
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:23:16.702485+00:00
-- url     : https://prove2.me/theorems/d61e2232-5bf3-58a3-9d1a-7e6a83d801ad
-- title:
--   Proposition5 Numerics: exp Fact big M Q
-- statement:
--   The Proposition5 Numerics construction uses the exp Fact big M Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L117-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L117-L144

import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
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
variable {n' r K m : ℕ} [NeZero n'] {Fr : Frames n' r} {p : ℕ} {hk : m + 1 = r + K} {J : ℕ} [NeZero J]
  {nL : ZMod J → ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.expFact_bigM_Q (hinj : Function.Injective fun x : TL J nL r => posOf n' (posTL Fr x))
    (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ)
    (h1 : ∀ x, multideg bp x = dPl x) (h2 : ∀ x, multideg bn x = dNo x) :
    ((expFact (bigM Fr p hk nL rho bp bn) : ℕ) : ℚ) = ((cstOf Fr p nL rho dPl dNo : ℕ) : ℚ) *
      ((expFact bp : ℕ) : ℚ) * ((expFact bn : ℕ) : ℚ) * gamPl Fr p nL rho bp * gamNo Fr p nL rho bn := by sorry
