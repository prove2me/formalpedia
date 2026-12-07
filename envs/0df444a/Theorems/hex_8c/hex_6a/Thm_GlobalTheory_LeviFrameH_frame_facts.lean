-- Prove2me | Theorems.hex_8c.hex_6a.Thm_GlobalTheory_LeviFrameH_frame_facts
-- name    : GlobalTheory.LeviFrameH.frame_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:03:22.66718+00:00
-- url     : https://prove2.me/theorems/8c6a784c-2517-5a34-b0ee-ce27dc266581
-- title:
--   Levi Frame H: frame facts
-- statement:
--   The Levi Frame H construction uses the frame facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviLiftOfAdaptedPlane.lean#L87-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviLiftOfAdaptedPlane.lean#L87-L162

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_d0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestriction
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_66.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSmallUnitary
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ca.hex_05.Thm_GlobalTheory_LeviFrame_frame_facts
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviFrameH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviFrameH.frame_facts (σ : E →ₐ[F] E) (B : Base F E) {d : ℕ} (W : Spc F E d) {r s d₁ : ℕ} (W₁ : Spc F E d₁)
    (H' : Plane E d d₁) {i₀ i₁ : ℕ} (hσ : IsCMExt F E σ) (hW : W.IsHerm σ B r s)
    (hH : H'.IsAdapted σ B W W₁ i₀ i₁) : ∃ π : Matrix (Fin d₁) (Fin d) E, π * H'.ι = 1 ∧ π *ᵥ H'.x = 0 ∧
      π *ᵥ H'.y = 0 ∧ H'.ιᵀ * W.J = W₁.J * π.map σ ∧ W.J * H'.ι.map σ = πᵀ * W₁.J := by sorry
