-- Prove2me | Theorems.hex_bf.hex_0b.Thm_GlobalTheory_DblVacGauss_nb_mulVec_mem
-- name    : GlobalTheory.DblVacGauss.nb_mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:17:05.243478+00:00
-- url     : https://prove2.me/theorems/bf0b83d8-7afd-5a70-9666-16a22ef960c9
-- title:
--   Dbl Vac Gauss: nb mul Vec mem
-- statement:
--   The Dbl Vac Gauss construction uses the nb mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumStabilizerGaussDecompositionBigCell.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumStabilizerGaussDecompositionBigCell.lean#L115-L129

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacGauss
open GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}

theorem GlobalTheory.DblVacGauss.nb_mulVec_mem {Z : Matrix (Fin d) (Fin d) (AE F E)}
    (hZ : ∀ w ∈ GlobalTheory.InertSph.latAt W v, Z *ᵥ w ∈ GlobalTheory.InertSph.latAt W v) :
    ∀ z ∈ latD W v, nb Z *ᵥ z ∈ latD W v := by sorry
