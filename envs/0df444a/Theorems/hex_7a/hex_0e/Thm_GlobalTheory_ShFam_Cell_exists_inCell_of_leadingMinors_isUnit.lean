-- Prove2me | Theorems.hex_7a.hex_0e.Thm_GlobalTheory_ShFam_Cell_exists_inCell_of_leadingMinors_isUnit
-- name    : GlobalTheory.ShFam.Cell.exists_inCell_of_leadingMinors_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:07:45.194584+00:00
-- url     : https://prove2.me/theorems/7a0ef2f7-eb72-5a32-8857-7b1f6902db44
-- title:
--   Cell: exists in Cell of leading Minors is Unit
-- statement:
--   The Cell construction uses the exists in Cell of leading Minors is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCellOfLeadingMinors.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCellOfLeadingMinors.lean#L115-L129

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellOfLeadingMinors
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
open Matrix
variable {R : Type} [CommRing R]

theorem GlobalTheory.ShFam.Cell.exists_inCell_of_leadingMinors_isUnit {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (w : Equiv.Perm (Fin m))
    (h : ∀ (k : ℕ) (hk : k ≤ m), IsUnit ((M.submatrix id w).submatrix (Fin.castLE hk) (Fin.castLE hk)).det) :
    ∃ a, InCell M w a := by sorry
