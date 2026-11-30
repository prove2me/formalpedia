-- Prove2me | Theorems.hex_93.hex_f0.Thm_UpperTheory_V_Z_IntegralApplyAeEq_cutLim
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.cutLim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:43.476962+00:00
-- url     : https://prove2.me/theorems/93f0e72f-2921-5de4-a870-ecf085f7313c
-- title:
--   Integral Apply Ae Eq: cut Lim
-- statement:
--   The Integral Apply Ae Eq construction uses the cut Lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/CutLim.lean#L8-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/CutLim.lean#L8-L55

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_28.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CutLaws
import Definitions.hex_21.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CutLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate

theorem UpperTheory.V.Z.IntegralApplyAeEq.cutLim :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] (u : L V), (∀ T : ℝ, Tendsto (fun t => cut V (Ioi T) (sh V t u)) atTop (𝓝 0)) ∧
      ∀ a d : ℝ, 0 < d → HasSum (fun n : ℤ => cut V (Ioc (a + n * d) (a + (n + 1) * d)) u) u := by sorry
