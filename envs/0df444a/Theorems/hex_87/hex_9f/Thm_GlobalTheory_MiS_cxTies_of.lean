-- Prove2me | Theorems.hex_87.hex_9f.Thm_GlobalTheory_MiS_cxTies_of
-- name    : GlobalTheory.MiS.cxTies_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:52:51.315486+00:00
-- url     : https://prove2.me/theorems/879f170a-8e17-5c1d-84c8-efd95be7a833
-- title:
--   Mi S: cx Ties of
-- statement:
--   The Mi S construction uses the cx Ties of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CxTiesOf.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CxTiesOf.lean#L70-L79

import Mathlib
import Definitions.hex_5e.hex_96.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiStarOfMid
import Definitions.hex_c5.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSI
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_a4.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FramesOKg2
import Definitions.hex_0a.hex_92.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SignsG
import Definitions.hex_47.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SEEPin
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx
  Formalism.IndefR.Links Formalism.L2.SG.PackageTie2 Formalism.L2.SG.KerJoinS Formalism.IndefR.CxPass
open GlobalTheory GlobalTheory.MiS
open Formalism Formalism.IndefR Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC}
attribute [instance] RealPack.fKs RealPack.nKs RealPack.aKs
variable {ex : Extra D L hT Gi Gl Kc Yd cX}

theorem GlobalTheory.MiS.cxTies_of {W : RealPack ex} (hH : HypAt W) (hLv : LevHyp W) (hR : TiesRest W) :
    CxTies (cxW W) W.Q.F.cr W.Q.F.cv (W.Q.F.eV (cxW W).zs) := by sorry
