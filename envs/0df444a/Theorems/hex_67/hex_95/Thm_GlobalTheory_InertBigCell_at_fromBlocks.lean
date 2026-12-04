-- Prove2me | Theorems.hex_67.hex_95.Thm_GlobalTheory_InertBigCell_at_fromBlocks
-- name    : GlobalTheory.InertBigCell.at_fromBlocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:48:48.370986+00:00
-- url     : https://prove2.me/theorems/6795024f-ba67-51ce-8272-9f3ed272f1fe
-- title:
--   Inert Big Cell: at from Blocks
-- statement:
--   The Inert Big Cell construction uses the at from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean#L110-L112

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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
variable {n : Type} [Fintype n] {v : Pl F}

theorem GlobalTheory.InertBigCell.at_fromBlocks {A B C D : Matrix n n (AE F E)} (hA : At (evFin F v) A) (hB : At (evFin F v) B)
    (hC : At (evFin F v) C) (hD : At (evFin F v) D) : At (evFin F v) (Matrix.fromBlocks A B C D) := by sorry
