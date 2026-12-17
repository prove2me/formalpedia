-- Prove2me | Theorems.hex_b8.hex_59.Thm_GlobalTheory_ShFam_Cell_exists_lowInv_mul_upperUni_of_leadingMinors
-- name    : GlobalTheory.ShFam.Cell.exists_lowInv_mul_upperUni_of_leadingMinors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:42:27.942242+00:00
-- url     : https://prove2.me/theorems/b8593663-570d-5e0e-be77-60224d64467b
-- title:
--   Cell: exists low Inv mul upper Uni of leading Minors
-- statement:
--   The Cell construction uses the exists low Inv mul upper Uni of leading Minors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCellOfLeadingMinors.lean#L12-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCellOfLeadingMinors.lean#L12-L113

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellOfLeadingMinors
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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

theorem GlobalTheory.ShFam.Cell.exists_lowInv_mul_upperUni_of_leadingMinors :
    ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) R),
      (∀ (k : ℕ) (hk : k ≤ n), IsUnit (N.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) →
      ∃ L U : Matrix (Fin n) (Fin n) R, IsLowInv L ∧ (∀ i j, j < i → U i j = 0) ∧ (∀ i, U i i = 1) ∧ N = L * U
  := by sorry
