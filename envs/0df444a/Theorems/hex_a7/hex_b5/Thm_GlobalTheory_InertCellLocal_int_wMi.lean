-- Prove2me | Theorems.hex_a7.hex_b5.Thm_GlobalTheory_InertCellLocal_int_wMi
-- name    : GlobalTheory.InertCellLocal.int_wMi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:46:19.71076+00:00
-- url     : https://prove2.me/theorems/a7b59bcb-6f11-555b-8af1-92e0dc414c06
-- title:
--   Inert Cell Local: int w Mi
-- statement:
--   The Inert Cell Local construction uses the int w Mi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBigCellLocalUnitaryDecomposition.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBigCellLocalUnitaryDecomposition.lean#L93-L101

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_8f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InLat2
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBigCellLocalUnitaryDecomposition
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
open GlobalTheory GlobalTheory.InertCellLocal
open Matrix GlobalTheory.InertBigCell
variable {K : Type} [Field K] {d : ℕ}

theorem GlobalTheory.InertCellLocal.int_wMi (O : ValuationSubring K) (b : GL (Fin d) K) (h2i : (2 : K)⁻¹ ∈ O) (z : Fin d ⊕ Fin d → K)
    (hz : InLat2 O b z) : ∀ i, (wMi b *ᵥ z) i ∈ O := by sorry
