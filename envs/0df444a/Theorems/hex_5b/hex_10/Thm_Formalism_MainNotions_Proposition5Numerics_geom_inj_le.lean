-- Prove2me | Theorems.hex_5b.hex_10.Thm_Formalism_MainNotions_Proposition5Numerics_geom_inj_le
-- name    : Formalism.MainNotions.Proposition5Numerics.geom_inj_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:06:38.197612+00:00
-- url     : https://prove2.me/theorems/5b10374b-74ea-5d32-b2e7-768f8963da1d
-- title:
--   Proposition5 Numerics: geom inj le
-- statement:
--   The Proposition5 Numerics construction uses the geom inj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L231-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L231-L240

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

theorem Formalism.MainNotions.Proposition5Numerics.geom_inj_le {ι : Type} [Fintype ι] (t : ι → ℕ) (ht : Function.Injective t) (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑ i, q ^ t i ≤ (1 - q)⁻¹ := by sorry
