-- Prove2me | Theorems.hex_62.hex_52.Thm_UpperTheory_ConvolutionTheory_R2_M_ideleSum
-- name    : UpperTheory.ConvolutionTheory.R2.M.ideleSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:52.495083+00:00
-- url     : https://prove2.me/theorems/62523772-cc1b-56c6-883f-eecad9428ad2
-- title:
--   M: idele Sum
-- statement:
--   The M construction uses the idele Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/IdeleSum.lean#L15-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/IdeleSum.lean#L15-L58

import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_b3.hex_33.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_IdeleSum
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

theorem UpperTheory.ConvolutionTheory.R2.M.ideleSum :
    ∀ (F : Type) [Field F] [NumberField F] (C : Set (IdeleGroup F)) (ρ : IdeleGroup F), IsCompact C → 1 < ab ρ → ∫⁻ a in ⋃ n : ℕ, (ρ ^ n * ·) '' C, M.wt a ∂(ideleMeasure F) < ⊤ := by sorry
