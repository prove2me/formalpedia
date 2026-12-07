-- Prove2me | Theorems.hex_b9.hex_01.Thm_GlobalTheory_ThetaConeSwap_tsum_integral_integral
-- name    : GlobalTheory.ThetaConeSwap.tsum_integral_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:40.28279+00:00
-- url     : https://prove2.me/theorems/b901ef7d-798b-558a-9056-9d2be8e28bbd
-- title:
--   Theta Cone Swap: tsum integral integral
-- statement:
--   The Theta Cone Swap construction uses the tsum integral integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralFinite.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralFinite.lean#L21-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_9b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFinite
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralFinite
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaConeSwap

theorem GlobalTheory.ThetaConeSwap.tsum_integral_integral {ι K L : Type} [Countable ι] [MeasurableSpace K] [MeasurableSpace L] (μK : Measure K)
    [IsFiniteMeasure μK] (μ : Measure L) [SFinite μ] (f : ι → K → L → ℂ) (hm : ∀ i, Measurable (Function.uncurry (f i)))
    (b : L → ENNReal) (hb : ∀ k l, ∑' i, ‖f i k l‖ₑ ≤ b l) (hI : ∫⁻ l, b l ∂μ < ⊤) :
    ∑' i, ∫ k, ∫ l, f i k l ∂μ ∂μK = ∫ k, ∫ l, ∑' i, f i k l ∂μ ∂μK := by sorry
