-- Prove2me | Theorems.hex_ab.hex_5c.Thm_Formalism_MainNotions_Proposition5Numerics_lg_le_four
-- name    : Formalism.MainNotions.Proposition5Numerics.lg_le_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:06:58.141917+00:00
-- url     : https://prove2.me/theorems/ab5c7dfd-48f5-5c9c-8a4d-78b36cf2c411
-- title:
--   Proposition5 Numerics: lg le four
-- statement:
--   The Proposition5 Numerics construction uses the lg le four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L205-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L205-L219

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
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
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Proposition5Numerics.lg_le_four (p r n : ℕ) (a : ℝ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hpa : (p : ℝ) ≤ a) (hn : (n : ℝ) + r ≤ a ^ 3) :
    lg p r n ≤ 4 * Real.logb p a := by sorry
