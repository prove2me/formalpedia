-- Prove2me | Theorems.hex_c7.hex_1b.Thm_Formalism_MainNotions_Proposition5Numerics_gamR_spec
-- name    : Formalism.MainNotions.Proposition5Numerics.gamR_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:30:01.899819+00:00
-- url     : https://prove2.me/theorems/c71b022a-0542-5cca-909a-dc5bba5ee677
-- title:
--   Proposition5 Numerics: gam R spec
-- statement:
--   The Proposition5 Numerics construction uses the gam R spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LevImgCoeffBigM.lean#L95-L99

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

theorem Formalism.MainNotions.Proposition5Numerics.gamR_spec (P rho be : ℕ) :
    ((rho + P * be).factorial : ℚ) =
      gamR P rho be * ((rho.factorial : ℚ) * (be.factorial : ℚ) * (P.factorial : ℚ) ^ be) := by sorry
