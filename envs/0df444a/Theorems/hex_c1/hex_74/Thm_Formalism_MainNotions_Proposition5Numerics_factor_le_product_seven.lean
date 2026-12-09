-- Prove2me | Theorems.hex_c1.hex_74.Thm_Formalism_MainNotions_Proposition5Numerics_factor_le_product_seven
-- name    : Formalism.MainNotions.Proposition5Numerics.factor_le_product_seven
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:44:43.576941+00:00
-- url     : https://prove2.me/theorems/c174910a-3834-5c72-89e8-ac8670963fdd
-- title:
--   Proposition5 Numerics: factor le product seven
-- statement:
--   The Proposition5 Numerics construction uses the factor le product seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L188-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L188-L203

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_0a.hex_72.Thm_Formalism_GrowthSums_KapPrime_u2
import Theorems.hex_98.hex_20.Thm_Formalism_GrowthSums_KapPrime_u3
import Theorems.hex_ef.hex_ca.Thm_Formalism_GrowthSums_KapPrime_u4
import Theorems.hex_1f.hex_dc.Thm_Formalism_GrowthSums_KapPrime_u5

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

theorem Formalism.MainNotions.Proposition5Numerics.factor_le_product_seven (u1 u2 u3 u4 u5 u6 u7 : ℝ) (h1 : 1 ≤ u1) (h2 : 1 ≤ u2) (h3 : 1 ≤ u3) (h4 : 1 ≤ u4) (h5 : 1 ≤ u5)
    (h6 : 1 ≤ u6) (h7 : 1 ≤ u7) :
    u2 * u4 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 ∧ u3 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 ∧
      u5 ≤ u1 * u2 * u3 * u4 * u5 * u6 * u7 := by sorry
