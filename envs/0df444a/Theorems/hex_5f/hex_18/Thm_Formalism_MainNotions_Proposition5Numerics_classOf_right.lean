-- Prove2me | Theorems.hex_5f.hex_18.Thm_Formalism_MainNotions_Proposition5Numerics_classOf_right
-- name    : Formalism.MainNotions.Proposition5Numerics.classOf_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:24:57.731575+00:00
-- url     : https://prove2.me/theorems/5f18cb3b-ce9b-5547-a562-ec5c16277151
-- title:
--   Proposition5 Numerics: class Of right
-- statement:
--   The Proposition5 Numerics construction uses the class Of right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L157-L159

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

theorem Formalism.MainNotions.Proposition5Numerics.classOf_right (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) (b : Fin K) :
    classOf Fr p hk nL mo (x, Fin.natAdd r b) = mo (noVar Fr hk nL x b) % lowP Fr p x := by sorry
