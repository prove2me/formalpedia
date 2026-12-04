-- Prove2me | Theorems.hex_ab.hex_8f.Thm_P2M_GlobalTheory_InertCellLocal_conj_form__17aa5655f3dd
-- name    : P2M_GlobalTheory_InertCellLocal_conj_form__17aa5655f3dd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:00.750485+00:00
-- url     : https://prove2.me/theorems/ab8f40b3-3d50-56c6-82ed-92fd343c9fa6
-- title:
--   P2 M Global Theory Inert Cell Local conj form  17aa5655f3dd: P2 M Global Theory Inert Cell Local conj form  17aa5655f3dd
-- statement:
--   The P2 M Global Theory Inert Cell Local conj form  17aa5655f3dd construction uses the P2 M Global Theory Inert Cell Local conj form  17aa5655f3dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBigCellLocalUnitaryDecomposition.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBigCellLocalUnitaryDecomposition.lean#L134-L136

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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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

theorem P2M_GlobalTheory_InertCellLocal_conj_form__17aa5655f3dd (c : K →+* K) {n : Type} [Fintype n] [DecidableEq n] (W Wi U D : Matrix n n K) :
    (W * U * Wi)ᵀ * D * (W * U * Wi).map c = Wiᵀ * (Uᵀ * (Wᵀ * D * W.map c) * U.map c) * Wi.map c := by sorry

alias «GlobalTheory».«InertCellLocal».«conj_form'» := P2M_GlobalTheory_InertCellLocal_conj_form__17aa5655f3dd
