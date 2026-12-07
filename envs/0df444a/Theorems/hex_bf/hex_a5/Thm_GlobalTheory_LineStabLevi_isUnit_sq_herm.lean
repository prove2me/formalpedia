-- Prove2me | Theorems.hex_bf.hex_a5.Thm_GlobalTheory_LineStabLevi_isUnit_sq_herm
-- name    : GlobalTheory.LineStabLevi.isUnit_sq_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:20.49552+00:00
-- url     : https://prove2.me/theorems/bfa58ce4-079d-5c4a-bd64-6fa64c976131
-- title:
--   Line Stab Levi: is Unit sq herm
-- statement:
--   The Line Stab Levi construction uses the is Unit sq herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L84-L96

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
variable {d d₁ : ℕ}

theorem GlobalTheory.LineStabLevi.isUnit_sq_herm (σ : E →ₐ[F] E) (hσ : ∀ z, σ (σ z) = z) (B : Base F E) {V : Spc F E d}
    {V₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s r₁ s₁ : ℕ} (hV : V.IsHerm σ B r s)
    (hV₁ : V₁.IsHerm σ B r₁ s₁) (hA : H.IsAdapted σ B V V₁ i₀ i₁) : IsUnit (PlaneLeviExt.sq hA.rank H) := by sorry
