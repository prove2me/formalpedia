-- Prove2me | Theorems.hex_8d.hex_a0.Thm_P2M_GlobalTheory_ThK_TorusCentre_orth_y__98fd28ab70df
-- name    : P2M_GlobalTheory_ThK_TorusCentre_orth_y__98fd28ab70df
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:10:30.605027+00:00
-- url     : https://prove2.me/theorems/8da05a70-4051-58bc-8675-ddfe60725465
-- title:
--   P2 M Global Theory Th K Torus Centre orth y  98fd28ab70df: P2 M Global Theory Th K Torus Centre orth y  98fd28ab70df
-- statement:
--   The P2 M Global Theory Th K Torus Centre orth y  98fd28ab70df construction uses the P2 M Global Theory Th K Torus Centre orth y  98fd28ab70df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L79-L82

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ : ℕ}

theorem P2M_GlobalTheory_ThK_TorusCentre_orth_y__98fd28ab70df (hσ : ∀ x, σ (σ x) = x) (hW : ∀ i j, σ (W.J j i) = -W.J i j) (hH : H.IsAdapted σ B W W₁ i₀ i₁) :
    H.y ᵥ* (W.J * H.ι.map σ) = 0 := by sorry

alias «GlobalTheory».«ThK».«TorusCentre».«orth_y'» := P2M_GlobalTheory_ThK_TorusCentre_orth_y__98fd28ab70df
