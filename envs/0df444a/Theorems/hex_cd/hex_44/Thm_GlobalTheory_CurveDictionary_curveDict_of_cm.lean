-- Prove2me | Theorems.hex_cd.hex_44.Thm_GlobalTheory_CurveDictionary_curveDict_of_cm
-- name    : GlobalTheory.CurveDictionary.curveDict_of_cm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:06:56.02882+00:00
-- url     : https://prove2.me/theorems/cd447626-5da6-5e79-955c-de9202fdf885
-- title:
--   Curve Dictionary: curve Dict of cm
-- statement:
--   The Curve Dictionary construction uses the curve Dict of cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CurveDictOfCm.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CurveDictOfCm.lean#L17-L20

import Mathlib
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Definitions.hex_0f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveLatticeSigmaTwoAlgebraicOfInvariantsAlgebraStatement
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedWeierstrassCurveTransformCoefficientsWStatement
import Definitions.hex_78.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BetaModelCoefficientsInvertLStatement
import Definitions.hex_e3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogCoordinatesExponentIsCoboundaryStatement
import Definitions.hex_89.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoboundaryIntegralLawRespectsSimeqStatement
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhEquivShortWeierstrassModelStatement
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaUnitFunctionShortModelIntegralStatement
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InverseSeriesFormalGroupIsoIntegralStatement
import Definitions.hex_56.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveDictOfCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CurveDictionary

theorem GlobalTheory.CurveDictionary.curveDict_of_cm : Formalism.L2.Th1.CM.CM2 → Formalism.L2.Th1.CM.CM3 → Formalism.L2.Th1.CM.CM4 →
    Formalism.L2.KerInert.Rep.CurveDict := by sorry
