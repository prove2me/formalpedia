-- Prove2me | Theorems.hex_87.hex_11.Thm_GlobalTheory_ArchSchA_mem_lagSetA_cz
-- name    : GlobalTheory.ArchSchA.mem_lagSetA_cz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:18:43.801146+00:00
-- url     : https://prove2.me/theorems/8711eae5-ba57-52fc-a1f9-93198a9f46cf
-- title:
--   Arch Sch A: mem lag Set A cz
-- statement:
--   The Arch Sch A construction uses the mem lag Set A cz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLagrangianSetArchimedean.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLagrangianSetArchimedean.lean#L41-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLagrangianSetArchimedean
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchSchA
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable (M : Model σ X W) (M₁ : Model σ X₁ W₁) (H : Plane E n n₁) (H' : Plane E d d₁)

theorem GlobalTheory.ArchSchA.mem_lagSetA_cz {c : Fin d₁ → AE F E} {z : Matrix (Fin n₁) (Fin d₁) (AE F E)} (hc : At (evI F) c)
    (hz : At (evI F) z) (hz1 : arch F (M₁.co.e z).1 = 0) :
    (arch F (M.co.e (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ c) + incM F H.ι * z * (incM F H'.ι)ᵀ)).1,
      arch F (M.co.e (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ c) + incM F H.ι * z * (incM F H'.ι)ᵀ)).2) ∈
      lagSetA M M₁ H H' := by sorry
