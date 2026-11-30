-- Prove2me | Theorems.hex_8b.hex_f6.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_ev_fst
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.ev_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:07:53.990115+00:00
-- url     : https://prove2.me/theorems/8bf6d285-be42-52bb-89df-625611299df8
-- title:
--   Excision Chart Ratio: ev fst
-- statement:
--   The Excision Chart Ratio construction uses the ev fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L58-L62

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

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.ev_fst {X Y : Spc} (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) (w : ((X ⨯ Y).obj n).obj U) :
    limit.π (pair X Y ⋙ ev n U) ⟨WalkingPair.left⟩ ((preservesLimitIso (ev n U) (pair X Y)).hom w) =
      ((prod.fst : X ⨯ Y ⟶ X).app n).app U w := by sorry
