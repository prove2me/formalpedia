-- Prove2me | Theorems.hex_5c.hex_f3.Thm_GlobalTheory_ThK_AdaptEv_VacIso_isotropic_key
-- name    : GlobalTheory.ThK.AdaptEv.VacIso.isotropic_key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:33:55.795339+00:00
-- url     : https://prove2.me/theorems/5cf3f90e-fb71-565d-b382-f95b101da08f
-- title:
--   Vac Iso: isotropic key
-- statement:
--   The Vac Iso construction uses the isotropic key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensAddRight.lean#L76-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensAddRight.lean#L76-L98

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosHomApply
import Definitions.hex_8f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensAddRight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv GlobalTheory.ThK.AdaptEv.VacIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.AdaptEv.VacIso.isotropic_key (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) {n d d₁ : ℕ} (JX : Matrix (Fin n) (Fin n) E)
    (JW : Matrix (Fin d) (Fin d) E) (hJ : ∀ i j, σ (JW j i) = -JW i j) (x₀ : Fin n → E) (w₀ : Fin d → E)
    (ι : Matrix (Fin d) (Fin d₁) E) (hx : form σ JX x₀ x₀ = 0) (hw : form σ JW w₀ w₀ = 0)
    (ho : ∀ u, form σ JW (ι *ᵥ u) w₀ = 0) (y : Fin n → AE F E) (z : Fin d₁ → AE F E) :
    hTens (cA σ) (incM F JX) (incM F JW)
      (Matrix.vecMulVec y (incV F w₀) + Matrix.vecMulVec (incV F x₀) (incM F ι *ᵥ z))
      (Matrix.vecMulVec y (incV F w₀) + Matrix.vecMulVec (incV F x₀) (incM F ι *ᵥ z)) = 0 := by sorry
