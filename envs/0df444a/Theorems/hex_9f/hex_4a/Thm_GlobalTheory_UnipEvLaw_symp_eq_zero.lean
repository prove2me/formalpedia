-- Prove2me | Theorems.hex_9f.hex_4a.Thm_GlobalTheory_UnipEvLaw_symp_eq_zero
-- name    : GlobalTheory.UnipEvLaw.symp_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:10.891982+00:00
-- url     : https://prove2.me/theorems/9f4a6fbf-b012-5348-9a92-ac537447a3ba
-- title:
--   Unip Ev Law: symp eq zero
-- statement:
--   The Unip Ev Law construction uses the symp eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairEigenUnique.lean#L56-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairEigenUnique.lean#L56-L77

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairEigenUnique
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
open GlobalTheory GlobalTheory.UnipEvLaw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.UnipEvLaw.symp_eq_zero (H' : Plane E d d₁) (hH : ∀ u, form σ W.J (H'.ι *ᵥ u) H'.x = 0) (ξ : AE F E)
    (JA : Matrix (Fin n) (Fin n) (AE F E)) (A : Matrix (Fin n) (Fin d₁) (AE F E)) (y : Fin n → AE F E) :
    symp (cA σ) ξ JA (incM F W.J) (A * (incM F H'.ι)ᵀ) (Matrix.vecMulVec y (incV F H'.x)) = 0 := by sorry
