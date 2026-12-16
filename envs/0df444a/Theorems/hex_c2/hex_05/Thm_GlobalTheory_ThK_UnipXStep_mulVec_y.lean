-- Prove2me | Theorems.hex_c2.hex_05.Thm_GlobalTheory_ThK_UnipXStep_mulVec_y
-- name    : GlobalTheory.ThK.UnipXStep.mulVec_y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:54:14.17849+00:00
-- url     : https://prove2.me/theorems/c205b868-9211-5f9d-b41e-10a0321f5709
-- title:
--   Unip XStep: mul Vec y
-- statement:
--   The Unip XStep construction uses the mul Vec y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedPlane.lean#L113-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedPlane.lean#L113-L159

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_b0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedPlane
import Theorems.hex_46.hex_0a.Thm_GlobalTheory_UnipLineHyp_mulVec_y
import Theorems.hex_75.hex_14.Thm_GlobalTheory_UnipLine_mulVec_y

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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipXStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.UnipXStep.mulVec_y {n d₂ : ℕ} {J : Matrix (Fin n) (Fin n) E} (H : Plane E n d₂)
    (hE : ∀ v : Fin n → E, ∃ (s t : E) (u : Fin d₂ → E), v = s • H.x + H.ι *ᵥ u + t • H.y)
    (hxx : form σ J H.x H.x = 0) (hyx : form σ J H.y H.x = 1) (horth : ∀ u, form σ J (H.ι *ᵥ u) H.x = 0)
    (u : UA σ J) (hux : mat u *ᵥ incV F H.x = incV F H.x) :
    ∃ (z₀ : Fin d₂ → AE F E) (c : AE F E), mat u *ᵥ incV F H.y = incV F H.y + incM F H.ι *ᵥ z₀ + c • incV F H.x := by sorry
