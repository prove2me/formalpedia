-- Prove2me | Theorems.hex_c3.hex_88.Thm_GlobalTheory_SmoothGrowth_weak_integral_fixed
-- name    : GlobalTheory.SmoothGrowth.weak_integral_fixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:02:26.809725+00:00
-- url     : https://prove2.me/theorems/c388fc5b-178f-52e0-a36c-5f0df8b7ae01
-- title:
--   Smooth Growth: weak integral fixed
-- statement:
--   The Smooth Growth construction uses the weak integral fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L132-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionSmoothL2.lean#L132-L142

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_c0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvolutionOperatorAeEqIntegralAdelicStatement
import Definitions.hex_90.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzPropertiesStatement
import Definitions.hex_0d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitaryStatement
import Definitions.hex_20.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalL2BoundHeightStatement
import Definitions.hex_14.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionSmoothL2
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothGrowth

theorem GlobalTheory.SmoothGrowth.weak_integral_fixed {X Z H : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure X) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (r : X × Z → H) (s : X → H) (a : X → ℂ) (e : Z → ℂ) (he : ∫ k, e k ∂ν = 1)
    (hr : ∀ g k, e k ≠ 0 → r (g, k) = s g) (u : H) :
    ∫ p, (a p.1 * e p.2) * ⟪u, r p⟫_ℂ ∂(μ.prod ν) = ∫ g, a g * ⟪u, s g⟫_ℂ ∂μ := by sorry
