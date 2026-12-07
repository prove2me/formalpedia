-- Prove2me | Theorems.hex_68.hex_14.Thm_GlobalTheory_ChiDetFun_chiDet_props
-- name    : GlobalTheory.ChiDetFun.chiDet_props
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:28:37.860641+00:00
-- url     : https://prove2.me/theorems/6814ed32-49b3-5a84-ac8c-e9b8b4d00fa2
-- title:
--   Chi Det Fun: chi Det props
-- statement:
--   The Chi Det Fun construction uses the chi Det props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiDetProps.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiDetProps.lean#L15-L52

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_5f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiDetProps
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.Doubling
open GlobalTheory GlobalTheory.ChiDetFun

theorem GlobalTheory.ChiDetFun.chiDet_props : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (W : Spc F E n)
    (χ : Chr F E), IsHecke F E χ →
    Continuous (fun h : UA σ W.J => (((χ (Matrix.GeneralLinearGroup.det h.1))⁻¹ : Circle) : ℂ)) ∧
    (∀ h : UA σ W.J, ‖(((χ (Matrix.GeneralLinearGroup.det h.1))⁻¹ : Circle) : ℂ)‖ = 1) ∧
    ∀ γ ∈ ratU σ W.J, ∀ h : UA σ W.J, (((χ (Matrix.GeneralLinearGroup.det (γ * h).1))⁻¹ : Circle) : ℂ) =
      (((χ (Matrix.GeneralLinearGroup.det h.1))⁻¹ : Circle) : ℂ) := by sorry
