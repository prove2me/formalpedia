-- Prove2me | Theorems.hex_ba.hex_0d.Thm_GlobalTheory_ConvCT_ct_conv_zero
-- name    : GlobalTheory.ConvCT.ct_conv_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:28:44.902768+00:00
-- url     : https://prove2.me/theorems/ba0d3153-3b13-557d-b75f-0c54e1ed3897
-- title:
--   Conv CT: ct conv zero
-- statement:
--   The Conv CT construction uses the ct conv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CtConvZero.lean#L15-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CtConvZero.lean#L15-L50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CtConvZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ConvCT
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.ConvCT.ct_conv_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {d d₁ : ℕ}
    (W : Spc F E d) (H' : Plane E d d₁) (μ : Measure (UA σ W.J)), μ.IsHaarMeasure →
    ∀ f φ : UA σ W.J → ℂ, Continuous f → (∃ C : ℝ, ∀ h, ‖f h‖ ≤ C) → Integrable φ μ → IsCT H' f 0 →
      IsCT H' (fun h => ∫ g, φ g * f (h * g) ∂μ) 0 := by sorry
