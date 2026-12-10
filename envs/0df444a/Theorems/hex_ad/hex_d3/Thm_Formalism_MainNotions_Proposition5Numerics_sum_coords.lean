-- Prove2me | Theorems.hex_ad.hex_d3.Thm_Formalism_MainNotions_Proposition5Numerics_sum_coords
-- name    : Formalism.MainNotions.Proposition5Numerics.sum_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:33:03.099315+00:00
-- url     : https://prove2.me/theorems/add362e5-876a-5503-8448-80dd8c44ffc6
-- title:
--   Proposition5 Numerics: sum coords
-- statement:
--   The Proposition5 Numerics construction uses the sum coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L161-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L161-L166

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.Proposition5Numerics.sum_coords (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) :
    multideg mo (posOf n' (posTL Fr x)) =
      ∑ a : Fin r, mo (plVar Fr hk nL x a) + ∑ b : Fin K, mo (noVar Fr hk nL x b) := by sorry
