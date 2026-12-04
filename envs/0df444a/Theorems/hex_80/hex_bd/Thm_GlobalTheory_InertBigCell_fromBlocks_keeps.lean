-- Prove2me | Theorems.hex_80.hex_bd.Thm_GlobalTheory_InertBigCell_fromBlocks_keeps
-- name    : GlobalTheory.InertBigCell.fromBlocks_keeps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:48:50.47184+00:00
-- url     : https://prove2.me/theorems/80bdcc35-0569-5310-8fd4-bd10ecc7f61f
-- title:
--   Inert Big Cell: from Blocks keeps
-- statement:
--   The Inert Big Cell construction uses the from Blocks keeps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L80-L85

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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
open GlobalTheory GlobalTheory.InertBigCell
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d : ℕ} {W : Spc F E d} {v : Pl F}

theorem GlobalTheory.InertBigCell.fromBlocks_keeps {A B C D : Matrix (Fin d) (Fin d) (AE F E)} (hA : Keeps W v A) (hB : Keeps W v B)
    (hC : Keeps W v C) (hD : Keeps W v D) :
    ∀ z ∈ GlobalTheory.InertDbl.latAtD W v, Matrix.fromBlocks A B C D *ᵥ z ∈ GlobalTheory.InertDbl.latAtD W v := by sorry
