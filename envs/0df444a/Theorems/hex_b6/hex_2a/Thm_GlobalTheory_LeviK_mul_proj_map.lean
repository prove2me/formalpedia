-- Prove2me | Theorems.hex_b6.hex_2a.Thm_GlobalTheory_LeviK_mul_proj_map
-- name    : GlobalTheory.LeviK.mul_proj_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:14.240501+00:00
-- url     : https://prove2.me/theorems/b62a173f-1c16-58aa-b018-f546c6de3281
-- title:
--   Levi K: mul proj map
-- statement:
--   The Levi K construction uses the mul proj map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L83-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d d₁ : ℕ}
variable {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin d₁) (Fin d₁) E} {ι : Matrix (Fin d) (Fin d₁) E}

theorem GlobalTheory.LeviK.mul_proj_map (hσ : ∀ e, σ (σ e) = e) (hJ : ∀ i j, σ (J j i) = -J i j) (hJ₁ : ∀ i j, σ (J₁ j i) = -J₁ i j)
    (h1 : J₁.det ≠ 0) : J₁ * (proj σ J J₁ ι).map σ = ιᵀ * J := by sorry
