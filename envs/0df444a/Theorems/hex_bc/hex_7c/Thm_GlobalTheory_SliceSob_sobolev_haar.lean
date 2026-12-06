-- Prove2me | Theorems.hex_bc.hex_7c.Thm_GlobalTheory_SliceSob_sobolev_haar
-- name    : GlobalTheory.SliceSob.sobolev_haar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:50.189332+00:00
-- url     : https://prove2.me/theorems/bc7cfa73-8799-524d-95c8-8c50e329fe4a
-- title:
--   Slice Sob: sobolev haar
-- statement:
--   The Slice Sob construction uses the sobolev haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevPointwiseBoundWords.lean#L43-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevPointwiseBoundWords.lean#L43-L94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntervalIntegralLeMulIntervalIntegralSq
import Definitions.hex_b6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevPointwiseBoundWords
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory GlobalTheory.SliceSob
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.SliceSob.sobolev_haar [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {D : ℕ} (b : Module.Basis (Fin D) ℝ V) :
    ∃ C : ℝ, ∀ g : V → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → ∀ S : ENNReal,
      (∀ l : List (Fin D), l.length ≤ D → ∫⁻ y, ‖dw (l.map b) g y‖ₑ ^ 2 ∂μ ≤ S) →
      ‖g 0‖ₑ ^ 2 ≤ ENNReal.ofReal C * S := by sorry
