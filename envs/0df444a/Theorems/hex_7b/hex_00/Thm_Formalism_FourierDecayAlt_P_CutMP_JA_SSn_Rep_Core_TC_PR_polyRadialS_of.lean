-- Prove2me | Theorems.hex_7b.hex_00.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_polyRadialS_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.polyRadialS_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:33.630591+00:00
-- url     : https://prove2.me/theorems/7b00843c-5024-58a0-bddd-f6f064e5bffd
-- title:
--   PR: poly Radial S of
-- statement:
--   The PR construction uses the poly Radial S of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRRest.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRRest.lean#L36-L38

import Definitions.hex_39.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRAsm
import Definitions.hex_f0.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTransfer
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Definitions.hex_39.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRKapLine
import Definitions.hex_3c.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRFibStable
import Definitions.hex_18.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRAlgSS
import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPhaseExtract
import Definitions.hex_95.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNe
import Definitions.hex_a5.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPCoreAsm
import Definitions.hex_e1.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRcLin
import Definitions.hex_8b.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRcSmooth
import Definitions.hex_b0.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRcComm
import Definitions.hex_d2.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPLeftCov
import Definitions.hex_36.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPRightCov
import Definitions.hex_ca.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPSecDeriv
import Definitions.hex_a9.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPPSCalc
import Definitions.hex_77.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerUnipotentHasRepresentation
import Definitions.hex_23.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseInvOfCut
import Definitions.hex_75.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
import Definitions.hex_19.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerUnipotentRotationHolds
import Definitions.hex_75.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHRotRadSp
import Definitions.hex_27.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHThtRot
import Definitions.hex_70.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.polyRadialS_of (hD : CP.Decomp) (hW : CP.WordPSVOfCut) : PolyRadialS := by sorry
