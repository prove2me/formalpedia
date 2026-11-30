-- Prove2me | Theorems.hex_b4.hex_0a.Thm_P2M_Formalism_L2_Th1_B_KKer_norm_c__le_610d107d5c46
-- name    : P2M_Formalism_L2_Th1_B_KKer_norm_c__le_610d107d5c46
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:58:20.983132+00:00
-- url     : https://prove2.me/theorems/b40a9e3b-154d-5a92-90b4-499e5eeca2a8
-- title:
--   P2 M Formalism L2 Th1 B KKer norm c  le 610d107d5c46: P2 M Formalism L2 Th1 B KKer norm c  le 610d107d5c46
-- statement:
--   The P2 M Formalism L2 Th1 B KKer norm c  le 610d107d5c46 construction uses the P2 M Formalism L2 Th1 B KKer norm c  le 610d107d5c46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NotInKernelOfMultiplierTorsion.lean#L87-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NotInKernelOfMultiplierTorsion.lean#L87-L105

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KKer
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem P2M_Formalism_L2_Th1_B_KKer_norm_c__le_610d107d5c46 (W : WeierstrassCurve K) (h1 : ‖W.a₁‖ ≤ 1) (h2 : ‖W.a₂‖ ≤ 1) (h3 : ‖W.a₃‖ ≤ 1)
    (h4 : ‖W.a₄‖ ≤ 1) : ‖W.c₄‖ ≤ 1 := by sorry

alias «Formalism».«L2».«Th1».«B».«KKer».«norm_c₄_le» := P2M_Formalism_L2_Th1_B_KKer_norm_c__le_610d107d5c46
