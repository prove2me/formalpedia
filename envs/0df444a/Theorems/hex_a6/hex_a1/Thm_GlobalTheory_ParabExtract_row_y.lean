-- Prove2me | Theorems.hex_a6.hex_a1.Thm_GlobalTheory_ParabExtract_row_y
-- name    : GlobalTheory.ParabExtract.row_y
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:41:14.649639+00:00
-- url     : https://prove2.me/theorems/a6a1ecce-0cd2-5093-9cc1-81e77f580a1d
-- title:
--   Parab Extract: row y
-- statement:
--   The Parab Extract construction uses the row y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerLeviDecomposition.lean#L58-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerLeviDecomposition.lean#L58-L84

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_49.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLeviDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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
open GlobalTheory GlobalTheory.ParabExtract
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ}

theorem GlobalTheory.ParabExtract.row_y (σ : E →ₐ[F] E) (J₁ : Matrix (Fin d₁) (Fin d₁) E) (q : Matrix (Fin d₁ ⊕ Fin 2) (Fin d₁ ⊕ Fin 2) (AE F E))
    (b : AE F E) (hq : qᵀ * incM F (Matrix.fromBlocks J₁ 0 0 hyp) * q.map (cA σ) = incM F (Matrix.fromBlocks J₁ 0 0 hyp))
    (hx : q *ᵥ Pi.single (Sum.inr 0) 1 = b • Pi.single (Sum.inr 0) 1) :
    q (Sum.inr 1) (Sum.inr 1) * cA σ b = 1 ∧ (∀ i, q (Sum.inr 1) (Sum.inl i) = 0) ∧
      (∀ i, q (Sum.inl i) (Sum.inr 0) = 0) ∧ q (Sum.inr 0) (Sum.inr 0) = b := by sorry
