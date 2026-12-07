-- Prove2me | Theorems.hex_a3.hex_8d.Thm_P2M_GlobalTheory_ArchSchA_zero_vecMulVec__f02c967d66bb
-- name    : P2M_GlobalTheory_ArchSchA_zero_vecMulVec__f02c967d66bb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:16:55.935849+00:00
-- url     : https://prove2.me/theorems/a38d10ba-c62e-536e-99d4-a107f57d7aa0
-- title:
--   P2 M Global Theory Arch Sch A zero vec Mul Vec  f02c967d66bb: P2 M Global Theory Arch Sch A zero vec Mul Vec  f02c967d66bb
-- statement:
--   The P2 M Global Theory Arch Sch A zero vec Mul Vec  f02c967d66bb construction uses the P2 M Global Theory Arch Sch A zero vec Mul Vec  f02c967d66bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLagrangianSetArchimedean.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLagrangianSetArchimedean.lean#L28-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLagrangianSetArchimedean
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

theorem P2M_GlobalTheory_ArchSchA_zero_vecMulVec__f02c967d66bb {m k : ℕ} (x : Fin k → AE F E) : Matrix.vecMulVec (0 : Fin m → AE F E) x = 0 := by sorry

alias «GlobalTheory».«ArchSchA».«zero_vecMulVec'» := P2M_GlobalTheory_ArchSchA_zero_vecMulVec__f02c967d66bb
