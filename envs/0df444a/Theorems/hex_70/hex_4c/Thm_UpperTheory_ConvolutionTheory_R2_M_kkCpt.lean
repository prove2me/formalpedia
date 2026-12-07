-- Prove2me | Theorems.hex_70.hex_4c.Thm_UpperTheory_ConvolutionTheory_R2_M_kkCpt
-- name    : UpperTheory.ConvolutionTheory.R2.M.kkCpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:19.746069+00:00
-- url     : https://prove2.me/theorems/704c2595-7879-5e6f-b76d-2d545613c490
-- title:
--   M: kk Cpt
-- statement:
--   The M construction uses the kk Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/KkCpt.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/KkCpt.lean#L11-L34

import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_44.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_EntryMul
import Definitions.hex_b4.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkFin
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory.ConvolutionTheory.R2

theorem UpperTheory.ConvolutionTheory.R2.M.kkCpt :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], KK F = (M.Ks F : Set (G1 F)) ∧ IsCompact (KK F) := by sorry
