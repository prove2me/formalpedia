-- Prove2me | Theorems.hex_65.hex_f7.Thm_P2M_GlobalTheory_ArchSchB_vecMulVec_zero__978904004060
-- name    : P2M_GlobalTheory_ArchSchB_vecMulVec_zero__978904004060
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:23:40.420311+00:00
-- url     : https://prove2.me/theorems/65f779ad-549a-5e7b-ba2f-d20826839b2f
-- title:
--   P2 M Global Theory Arch Sch B vec Mul Vec zero  978904004060: P2 M Global Theory Arch Sch B vec Mul Vec zero  978904004060
-- statement:
--   The P2 M Global Theory Arch Sch B vec Mul Vec zero  978904004060 construction uses the P2 M Global Theory Arch Sch B vec Mul Vec zero  978904004060 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AtVecMulVecRight.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AtVecMulVecRight.lean#L56-L57

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelAlt
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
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
open GlobalTheory GlobalTheory.ArchSchB
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}

theorem P2M_GlobalTheory_ArchSchB_vecMulVec_zero__978904004060 {m k : ℕ} (x : Fin m → AE F E) : Matrix.vecMulVec x (0 : Fin k → AE F E) = 0 := by sorry

alias «GlobalTheory».«ArchSchB».«vecMulVec_zero'» := P2M_GlobalTheory_ArchSchB_vecMulVec_zero__978904004060
