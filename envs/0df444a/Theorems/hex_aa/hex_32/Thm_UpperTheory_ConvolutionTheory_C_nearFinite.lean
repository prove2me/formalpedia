-- Prove2me | Theorems.hex_aa.hex_32.Thm_UpperTheory_ConvolutionTheory_C_nearFinite
-- name    : UpperTheory.ConvolutionTheory.C.nearFinite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:52:10.710527+00:00
-- url     : https://prove2.me/theorems/aa32c9ad-4da9-5c3f-ba1e-036e650ce646
-- title:
--   C: near Finite
-- statement:
--   The C construction uses the near Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/NearFinite.lean#L12-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/NearFinite.lean#L12-L88

import Definitions.hex_c6.hex_0a.Def_Development_AutomorphicArithmetic_TwistedTraces_CasimirEqOfOrthonormalBases
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSignedBasisLieSubalgebraExpCompact
import Definitions.hex_c3.hex_9a.Def_Development_AutomorphicArithmetic_TwistedTraces_NormCuspVecLGkActionLeOfAevalEqZero
import Definitions.hex_99.hex_2e.Def_Development_AutomorphicArithmetic_TwistedTraces_NormApplyLeOfLaplacianLowerBound
import Definitions.hex_c9.hex_04.Def_Development_AutomorphicArithmetic_TwistedTraces_ReInnerGeOfSpanEigenvectors
import Definitions.hex_40.hex_26.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalCuspFormsOfLevelAndDerivOpBound
import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_70.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_NearFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology

theorem UpperTheory.ConvolutionTheory.C.nearFinite :
    UpperTheory.ConvolutionTheory.C.NearFinite := by sorry
