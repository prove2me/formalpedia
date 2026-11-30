-- Prove2me | Theorems.hex_8d.hex_f7.Thm_GlobalTheory_ConvContRep_continuous_conv
-- name    : GlobalTheory.ConvContRep.continuous_conv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:02.18113+00:00
-- url     : https://prove2.me/theorems/8df7d930-4498-572d-9b74-b31b045c9744
-- title:
--   Conv Cont Rep: continuous conv
-- statement:
--   The Conv Cont Rep construction uses the continuous conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousConv.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousConv.lean#L14-L40

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_f8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvolutionOperatorAeEqIntegralAdelic
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompactStatement
import Definitions.hex_67.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousConv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvContRep

theorem GlobalTheory.ConvContRep.continuous_conv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) (ψ f : G → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hf : AEStronglyMeasurable f μ) (hi : ∀ C, IsCompact C → IntegrableOn f C μ) :
    Continuous fun x => ∫ z, ψ (x⁻¹ * z) * f z ∂μ := by sorry
