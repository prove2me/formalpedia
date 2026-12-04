-- Prove2me | Theorems.hex_95.hex_55.Thm_CrystallineSemistableComparison_Onto_appLE_bij_of_image2
-- name    : CrystallineSemistableComparison.Onto.appLE_bij_of_image2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:20:39.154338+00:00
-- url     : https://prove2.me/theorems/955524d4-6605-5f3c-b3b0-c0df84830181
-- title:
--   Onto: app LE bij of image2
-- statement:
--   The Onto construction uses the app LE bij of image2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L39-L43

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.appLE_bij_of_image2 {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (U : Y.Opens) (V : X.Opens)
    (hU : f ''ᵁ V = U) (e : V ≤ f ⁻¹ᵁ U) : Function.Bijective (f.appLE U V e).hom := by sorry
