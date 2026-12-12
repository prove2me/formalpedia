-- Prove2me | Theorems.hex_bc.hex_20.Thm_GlobalTheory_DblWeilSecond_topC_mul_blk
-- name    : GlobalTheory.DblWeilSecond.topC_mul_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:55:46.555548+00:00
-- url     : https://prove2.me/theorems/bc203660-7d50-5c66-aa68-0bd31e91f343
-- title:
--   Dbl Weil Second: top C mul blk
-- statement:
--   The Dbl Weil Second construction uses the top C mul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopCMulBlk.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopCMulBlk.lean#L23-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledModelDarbouxWeilActionStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairEmbeddingBlockDiagonalStatement
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairDarbouxSeesawStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopCMulBlk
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblWeilSecond
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblWeilSecond.topC_mul_blk {n d : ℕ} (u : Matrix (Fin n) (Fin (d + d)) (AE F E)) (A C : Matrix (Fin d) (Fin d) (AE F E)) :
    topC (u * (blkMat finSumFinEquiv A C)ᵀ) = topC u * Aᵀ := by sorry
