-- Prove2me | Theorems.hex_d7.hex_cd.Thm_GlobalTheory_LineStabLevi_frQ_unitary
-- name    : GlobalTheory.LineStabLevi.frQ_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:28.981603+00:00
-- url     : https://prove2.me/theorems/d7cd1c4e-40dc-5858-8061-56d1cdaaf995
-- title:
--   Line Stab Levi: fr Q unitary
-- statement:
--   The Line Stab Levi construction uses the fr Q unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L164-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L164-L175

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}

theorem GlobalTheory.LineStabLevi.frQ_unitary (σ : E →ₐ[F] E) (hσ : ∀ z, σ (σ z) = z) (B : Base F E) {V : Spc F E d}
    {V₁ : Spc F E d₁} {i₀ i₁ r s : ℕ} (hV : V.IsHerm σ B r s) (hA : H.IsAdapted σ B V V₁ i₀ i₁)
    (hu : IsUnit (PlaneLeviExt.sq hd H)) (P : Matrix (Fin d) (Fin d) (AE F E))
    (hP : Pᵀ * incM F V.J * P.map (cA σ) = incM F V.J) :
    (frQ hd H P)ᵀ * incM F (Matrix.fromBlocks V₁.J 0 0 hypH) * (frQ hd H P).map (cA σ) =
      incM F (Matrix.fromBlocks V₁.J 0 0 hypH) := by sorry
