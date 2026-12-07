-- Prove2me | Theorems.hex_80.hex_da.Thm_GlobalTheory_UnipCompact_shear_to
-- name    : GlobalTheory.UnipCompact.shear_to
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:35.610967+00:00
-- url     : https://prove2.me/theorems/80da0dc5-4127-5667-aa8a-1f0bdbe251eb
-- title:
--   Unip Compact: shear to
-- statement:
--   The Unip Compact construction uses the shear to property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoundedHeightReduction.lean#L286-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoundedHeightReduction.lean#L286-L305

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_e3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDeterminantNeZeroStatement
import Definitions.hex_5c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorDecompositionAlongAdaptedPlaneStatement
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoundedHeightReduction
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
noncomputable section
open GlobalTheory GlobalTheory.UnipCompact
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) E} {x y : Fin d → E} {ι : Matrix (Fin d) (Fin d₁) E}

theorem GlobalTheory.UnipCompact.shear_to (hxy : form σ J x y = 1) (hxx : form σ J x x = 0)
    (hyx : form σ J y x = -1) (horth : ∀ u, form σ J (ι *ᵥ u) x = 0)
    (hdec : ∀ v : Fin d → AE F E, ∃ (a b : AE F E) (z : Fin d₁ → AE F E), v = a • incV F x + incM F ι *ᵥ z + b • incV F y)
    (M : Matrix (Fin d) (Fin d) (AE F E)) (hM : M *ᵥ incV F x = incV F x)
    (hz : ∀ z : Fin d₁ → AE F E, ∃ a : AE F E, M *ᵥ (incM F ι *ᵥ z) = incM F ι *ᵥ z + a • incV F x) :
    (1 - incM F (E1 σ J x y)) * (M - 1) * (1 - incM F (E3 σ J x y)) = 0 := by sorry
