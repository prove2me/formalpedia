-- Prove2me | Theorems.hex_87.hex_a5.Thm_P2M_GlobalTheory_ThetaSumCone_tsum_lintegral_le__9a2fb0f8220c
-- name    : P2M_GlobalTheory_ThetaSumCone_tsum_lintegral_le__9a2fb0f8220c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:41.168783+00:00
-- url     : https://prove2.me/theorems/87a5aa36-11c8-5226-a357-bf2240bd8547
-- title:
--   P2 M Global Theory Theta Sum Cone tsum lintegral le  9a2fb0f8220c: P2 M Global Theory Theta Sum Cone tsum lintegral le  9a2fb0f8220c
-- statement:
--   The P2 M Global Theory Theta Sum Cone tsum lintegral le  9a2fb0f8220c construction uses the P2 M Global Theory Theta Sum Cone tsum lintegral le  9a2fb0f8220c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizer.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizer.lean#L23-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteAndIsInvInvariantOfContinuousIntegrab
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_b5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFiniteStatement
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarMeasureUnfoldStatement
import Definitions.hex_fa.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEvaluationTripleCaseA
import Definitions.hex_8e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThetaSumCone

theorem P2M_GlobalTheory_ThetaSumCone_tsum_lintegral_le__9a2fb0f8220c {α ι : Type} [MeasurableSpace α] (μ : Measure α) (g : ι → α → ENNReal) :
    ∑' i, ∫⁻ a, g i a ∂μ ≤ ∫⁻ a, ∑' i, g i a ∂μ := by sorry

alias «GlobalTheory».«ThetaSumCone».«tsum_lintegral_le'» := P2M_GlobalTheory_ThetaSumCone_tsum_lintegral_le__9a2fb0f8220c
