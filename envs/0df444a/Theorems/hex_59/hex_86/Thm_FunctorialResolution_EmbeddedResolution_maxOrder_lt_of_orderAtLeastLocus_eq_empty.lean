-- Prove2me | Theorems.hex_59.hex_86.Thm_FunctorialResolution_EmbeddedResolution_maxOrder_lt_of_orderAtLeastLocus_eq_empty
-- name    : FunctorialResolution.EmbeddedResolution.maxOrder_lt_of_orderAtLeastLocus_eq_empty
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:30:50.178297+00:00
-- url     : https://prove2.me/theorems/5986ee42-1757-581f-8279-a14fb511619a
-- title:
--   Embedded Resolution: max Order lt of order At Least Locus eq empty
-- statement:
--   The Embedded Resolution construction uses the max Order lt of order At Least Locus eq empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MaxOrder.lean#L79-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MaxOrder.lean#L79-L99

import Mathlib
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_63.hex_73.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtMultiplicativity
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_da.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MaxOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X : Scheme.{u}}

theorem FunctorialResolution.EmbeddedResolution.maxOrder_lt_of_orderAtLeastLocus_eq_empty (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : orderAtLeastLocus N c = ∅) :
    maxOrder N < c := by sorry
