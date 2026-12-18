-- Prove2me | Theorems.hex_61.hex_89.Thm_UpperTheory_Top_shapeWin
-- name    : UpperTheory.Top.shapeWin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:57:19.438112+00:00
-- url     : https://prove2.me/theorems/61899e87-21a3-55cf-b526-e25eceae0101
-- title:
--   Top: shape Win
-- statement:
--   The Top construction uses the shape Win property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ShapeWin.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ShapeWin.lean#L27-L49

import Mathlib
import Definitions.hex_2f.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_TopShape
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_7d.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSISel
import Definitions.hex_f3.hex_f3.Def_Development_AutomorphicArithmetic_CharacterBoxes_DesWin
import Definitions.hex_23.hex_04.Def_Development_AutomorphicArithmetic_CharacterBoxes_ZeroFreeAllOfTopG
import Definitions.hex_f7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkEx
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkG
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkEta
import Definitions.hex_75.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkGl
import Definitions.hex_09.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkIRROfJoinEx
import Definitions.hex_6f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallLevelRankEqClosedOfLevelProjectionSurjective
import Definitions.hex_d0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkAlt
import Definitions.hex_fd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClosedFamilyAdmissibleTwistLink
import Definitions.hex_e4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelectionClosedOfWuDecay
import Definitions.hex_b8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkBrest
import Definitions.hex_1d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WireSel
import Definitions.hex_c5.hex_92.Def_Development_AutomorphicArithmetic_CharacterBoxes_ShapeWin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT Formalism.L2.Top3 Formalism.L2.Top4
set_option maxHeartbeats 2000000

theorem UpperTheory.Top.shapeWin : GlobalTheory.GLq.Green → GlobalTheory.Fc.TopShape True True (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) UpperTheory.Top.TopG := by sorry
