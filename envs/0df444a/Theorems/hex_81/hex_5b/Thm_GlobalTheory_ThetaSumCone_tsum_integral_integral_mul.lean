-- Prove2me | Theorems.hex_81.hex_5b.Thm_GlobalTheory_ThetaSumCone_tsum_integral_integral_mul
-- name    : GlobalTheory.ThetaSumCone.tsum_integral_integral_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:16.724163+00:00
-- url     : https://prove2.me/theorems/815bcdd4-ecc6-5067-8d1c-ef2809cb5012
-- title:
--   Theta Sum Cone: tsum integral integral mul
-- statement:
--   The Theta Sum Cone construction uses the tsum integral integral mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizer.lean#L34-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizer.lean#L34-L69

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
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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

theorem GlobalTheory.ThetaSumCone.tsum_integral_integral_mul {K L ι : Type} [MeasurableSpace K] [MeasurableSpace L] [Countable ι]
    (μK : Measure K) (μ : Measure L) [SFinite μK] [SFinite μ]
    (f : K → L → ι → ℂ) (w : L → ℂ)
    (hf : ∀ i, AEStronglyMeasurable (fun p : K × L => f p.1 p.2 i) (μK.prod μ))
    (hw : AEStronglyMeasurable w μ)
    (hs : ∑' i, ∫⁻ k, ∫⁻ l, ‖f k l i‖ₑ * ‖w l‖ₑ ∂μ ∂μK ≠ ⊤) :
    ∑' i, ∫ k, ∫ l, f k l i * w l ∂μ ∂μK = ∫ k, ∫ l, w l * ∑' i, f k l i ∂μ ∂μK := by sorry
