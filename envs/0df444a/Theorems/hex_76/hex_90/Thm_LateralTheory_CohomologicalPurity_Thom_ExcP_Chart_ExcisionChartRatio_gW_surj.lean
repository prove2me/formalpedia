-- Prove2me | Theorems.hex_76.hex_90.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_gW_surj
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.gW_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:52.754151+00:00
-- url     : https://prove2.me/theorems/7690fc2e-5db0-5f59-995b-eac3e420834e
-- title:
--   Excision Chart Ratio: g W surj
-- statement:
--   The Excision Chart Ratio construction uses the g W surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L289-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L289-L328

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.gW_surj (n : ℕ) (U : Scheme.{0}ᵒᵖ)
    (y : Fin (n + 1) → (yoneda.obj (Spec (CommRingCat.of (LaurentPolynomial (AP d R))))).obj U)
    (z : (yoneda.obj (Spec (CommRingCat.of (AP d R)))).obj U)
    (hy : ∀ i, (yoneda.map (fW d R)).app U (y i) = z) :
    ∃ x, ∀ i, (gW d R).app U (((W d R).map (vtx n i).op).app U x) = y i := by sorry
