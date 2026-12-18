-- Prove2me | Theorems.hex_7c.hex_ea.Thm_UpperTheory_ConvolutionTheory_R2_D_measAct
-- name    : UpperTheory.ConvolutionTheory.R2.D.measAct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:14:50.752619+00:00
-- url     : https://prove2.me/theorems/7ceae664-6ec4-5b49-85d4-99353ef1632d
-- title:
--   D: meas Act
-- statement:
--   The D construction uses the meas Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/MeasAct.lean#L174-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/MeasAct.lean#L174-L193

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_a7.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_ActMat
import Definitions.hex_dd.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_DetAE
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_ac.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_MeasAct
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
noncomputable section

theorem UpperTheory.ConvolutionTheory.R2.D.measAct :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E) (h : GL (Fin 2) (A E)),
    Measure.map (D.act h) (adeleMeasurePi F) = ENNReal.ofReal ((ab (nu F h))⁻¹ ^ 2) • adeleMeasurePi F (ι := Fin 4) := by sorry
