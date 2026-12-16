-- Prove2me | Theorems.hex_d2.hex_02.Thm_GlobalTheory_PlugPt_ties_of_tiesB
-- name    : GlobalTheory.PlugPt.ties_of_tiesB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:53:02.794626+00:00
-- url     : https://prove2.me/theorems/d2021fe1-66c3-5c4d-a374-88ddfe51b4a6
-- title:
--   Plug Pt: ties of ties B
-- statement:
--   The Plug Pt construction uses the ties of ties B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TiesOfTiesB.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TiesOfTiesB.lean#L11-L18

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PathCoreConditionsOfParametersFreeConditionsStatement
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TiesOfTiesB
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlugPt

theorem GlobalTheory.PlugPt.ties_of_tiesB : ∀ (D : D7) (O : GlobalTheory.EX.OB.Obj D) (c : ℝ) (b : BdPt D O c), TiesB D O c b →
    GlobalTheory.FinalJoin2.FieldSmall D O.L → b.Realised → GlobalTheory.EX.DQ.TwAllAt D O.ex.nch O.ex.xd → b.Ties := by sorry
