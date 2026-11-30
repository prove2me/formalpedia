-- Prove2me | Theorems.hex_5a.hex_58.Thm_LateralTheory_CohomologicalPurity_ChartCut_chart_of_data
-- name    : LateralTheory.CohomologicalPurity.ChartCut.chart_of_data
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:28.388134+00:00
-- url     : https://prove2.me/theorems/5a58d5aa-4795-5ee1-a008-45ef0c19d836
-- title:
--   Chart Cut: chart of data
-- statement:
--   The Chart Cut construction uses the chart of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdPf.lean#L8-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdPf.lean#L8-L72

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_6e.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbhdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut

theorem LateralTheory.CohomologicalPurity.ChartCut.chart_of_data (hS : LeafSec) {d : ℕ} {A T : Type} [CommRing A] [CommRing T] (I : Ideal A) (x : Fin d → A)
    (ι : A →+* T) (κ : MvPolynomial (Fin d) (A ⧸ I) →+* T) (μ : T →+* A ⧸ I)
    (hι : ι.Etale) (hκ : κ.Etale) (hμι : μ.comp ι = Ideal.Quotient.mk I)
    (hμκ : μ.comp κ = MvPolynomial.constantCoeff) (hx : ∀ j, ι (x j) = κ (MvPolynomial.X j))
    (hI : I = Ideal.span (Set.range x)) : Chart d A I := by sorry
