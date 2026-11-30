-- Prove2me | Theorems.hex_4f.hex_a9.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__2ec92fe27907
-- name    : P2M_DirectedMap_Dihomotopy_spv_aux__2ec92fe27907
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:34:28.418045+00:00
-- url     : https://prove2.me/theorems/4fa940ee-f830-42f1-a190-08905a2f3914
-- title:
--   P2 M Directed Map Dihomotopy spv aux  2ec92fe27907: P2 M Directed Map Dihomotopy spv aux  2ec92fe27907
-- statement:
--   If `t ≤ (i+1)/(n+1)`, then `(σ q) * t + q ≤ (i+2)/(n+2)`, where `q = 1/(n+2)`
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L264-L271
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L264-L271

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I
import Theorems.hex_6e.hex_5a.Thm_unitIAux_zero_le

set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}

theorem P2M_DirectedMap_Dihomotopy_spv_aux__2ec92fe27907 {t : I} {n i : ℕ} (hi : i < n.succ) (ht : t ≤ Fraction (Nat.succ_pos n) (Nat.succ_le_of_lt hi)) :
    (⟨_, interp_left_mem_I (Fraction (Nat.succ_pos n.succ) (Nat.succ_le_succ (Nat.zero_le n.succ))) t⟩ : I) ≤
      Fraction (Nat.succ_pos n.succ) (Nat.succ_le_of_lt (Nat.succ_lt_succ hi)) := by sorry

alias «DirectedMap».«Dihomotopy».«spv_aux₂» := P2M_DirectedMap_Dihomotopy_spv_aux__2ec92fe27907
