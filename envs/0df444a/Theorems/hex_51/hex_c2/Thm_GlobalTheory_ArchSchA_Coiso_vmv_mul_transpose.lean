-- Prove2me | Theorems.hex_51.hex_c2.Thm_GlobalTheory_ArchSchA_Coiso_vmv_mul_transpose
-- name    : GlobalTheory.ArchSchA.Coiso.vmv_mul_transpose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:41:39.723652+00:00
-- url     : https://prove2.me/theorems/51c26073-de07-5507-bdb2-00d2344c494f
-- title:
--   Coiso: vmv mul transpose
-- statement:
--   The Coiso construction uses the vmv mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesGoodModelsLocal.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanesGoodModelsLocal.lean#L133-L137

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLagrangianSetArchimedean
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCm
import Definitions.hex_f5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianEq
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
import Definitions.hex_f7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesGoodModelsLocal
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB GlobalTheory.ArchSchA
noncomputable section
open GlobalTheory GlobalTheory.ArchSchA GlobalTheory.ArchSchA.Coiso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ArchSchA.Coiso.vmv_mul_transpose {m k l : ℕ} (x : Fin m → AE F E) (c : Fin k → AE F E) (P : Matrix (Fin l) (Fin k) (AE F E)) :
    Matrix.vecMulVec x c * Pᵀ = Matrix.vecMulVec x (P *ᵥ c) := by sorry
