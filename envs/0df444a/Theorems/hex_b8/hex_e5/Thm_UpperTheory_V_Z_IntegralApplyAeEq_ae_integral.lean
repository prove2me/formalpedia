-- Prove2me | Theorems.hex_b8.hex_e5.Thm_UpperTheory_V_Z_IntegralApplyAeEq_ae_integral
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.ae_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:17.12213+00:00
-- url     : https://prove2.me/theorems/b8e59438-7672-5cb0-95dd-e51039f568c0
-- title:
--   Integral Apply Ae Eq: ae integral
-- statement:
--   The Integral Apply Ae Eq construction uses the ae integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/AeIntegral.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/AeIntegral.lean#L6-L41

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_83.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_AeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology
open scoped InnerProductSpace ENNReal

theorem UpperTheory.V.Z.IntegralApplyAeEq.ae_integral {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (μ : Measure ℝ) [SFinite μ] (G : ℝ → L W) (hG : Integrable G μ) (g : ℝ × ℝ → W)
    (hg : AEStronglyMeasurable g (μ.prod volume)) (h : ∀ᵐ t ∂μ, ∀ᵐ x : ℝ, G t x = g (t, x)) :
    ∀ᵐ x : ℝ, (∫ t, G t ∂μ : L W) x = ∫ t, g (t, x) ∂μ := by sorry
