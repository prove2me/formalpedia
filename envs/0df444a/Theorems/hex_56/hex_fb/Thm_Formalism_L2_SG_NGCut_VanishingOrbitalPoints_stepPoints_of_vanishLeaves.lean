-- Prove2me | Theorems.hex_56.hex_fb.Thm_Formalism_L2_SG_NGCut_VanishingOrbitalPoints_stepPoints_of_vanishLeaves
-- name    : Formalism.L2.SG.NGCut.VanishingOrbitalPoints.stepPoints_of_vanishLeaves
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:43.877769+00:00
-- url     : https://prove2.me/theorems/56fbc444-37b7-5eb4-ac0a-a7d62fcde6d3
-- title:
--   Vanishing Orbital Points: step Points of vanish Leaves
-- statement:
--   The Vanishing Orbital Points construction uses the step Points of vanish Leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/VanishingOrbitalPoints.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/VanishingOrbitalPoints.lean#L34-L38

import Mathlib
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_13.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockEndMinorsOfCell
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_37.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_VanishingOrbitalPoints
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.VanishingOrbitalPoints
open Formalism.L2.SG.TermOp.Vanish

theorem Formalism.L2.SG.NGCut.VanishingOrbitalPoints.stepPoints_of_vanishLeaves (hA : AvgCore) (hU : GinfUnimod) (hN : NLamNinf) (hC : ChiTrivialC)
    (hG : PsiInfChar) (h1 : RClosedC) (h2 : RODiscreteC) (h3 : RCocompactC) (h4 : NonRelCharC) :
    Formalism.L2.SG.NGCut.StepPoints := by sorry
