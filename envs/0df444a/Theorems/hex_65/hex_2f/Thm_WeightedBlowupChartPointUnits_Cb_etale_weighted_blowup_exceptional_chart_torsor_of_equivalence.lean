-- Prove2me | Theorems.hex_65.hex_2f.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
-- name    : WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:07:54.64424+00:00
-- url     : https://prove2.me/theorems/652fa754-9494-55a1-93f9-4e0b43ac6092
-- title:
--   Cb: etale weighted blowup exceptional chart torsor of equivalence
-- statement:
--   The Cb construction uses the etale weighted blowup exceptional chart torsor of equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L588-L597
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L588-L597

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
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
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence :
    LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWEqvR → LateralTheory.CohomologicalPurity.Thom.LeafGeo → LateralTheory.CohomologicalPurity.LeafBd → LateralTheory.CohomologicalPurity.Thom.LeafExcSp → LateralTheory.CohomologicalPurity.LeafExc → LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWTors := by sorry
