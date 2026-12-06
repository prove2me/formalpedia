-- Prove2me | Theorems.hex_ba.hex_58.Thm_GlobalTheory_RunWeightTest_main
-- name    : GlobalTheory.RunWeightTest.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:33:28.654487+00:00
-- url     : https://prove2.me/theorems/ba582fba-fbfb-5008-a76f-c499bff1f614
-- title:
--   Run Weight Test: main
-- statement:
--   The Run Weight Test construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EntriesOfGaps.lean#L146-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EntriesOfGaps.lean#L146-L169

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EntriesOfGaps
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_AdditiveBiext_main
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_ChartCmp_FrameRatio_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_DepthBoundTest_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunWeightTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons
variable {D : D7} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}

theorem GlobalTheory.RunWeightTest.main (Tp : ParamsT D L P) (hK : DV.KapDef D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    WeightAlgebra.IsL D (kaR Tp hK j) (lR Tp hK j) Tp.TO Tp.nWn ∧
      WeightAlgebra.IsF' (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO Tp.nP ∧
      kaR Tp hK j = WeightAlgebra.wadd (fR Tp hK j) (WeightAlgebra.wsmul Tp.TO (lR Tp hK j)) := by sorry
