-- Prove2me | Theorems.hex_9d.hex_7f.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__4442c76220c9
-- name    : P2M_DirectedMap_Dihomotopy_spv_aux__4442c76220c9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:31.05423+00:00
-- url     : https://prove2.me/theorems/9d7f9d93-afd0-5a3e-bb6a-358902661c76
-- title:
--   P2 M Directed Map Dihomotopy spv aux  4442c76220c9: P2 M Directed Map Dihomotopy spv aux  4442c76220c9
-- statement:
--   If `i/(n+1) ≤ t`, then `(i+1)/(n+2) ≤ (σ q) * t + q`, where `q = 1/(n+2)`
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L232-L239
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L232-L239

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

theorem P2M_DirectedMap_Dihomotopy_spv_aux__4442c76220c9 {t : I} {n i : ℕ} (hi : i < n.succ) (ht : Fraction (Nat.succ_pos n) (le_of_lt hi) ≤ t) :
  Fraction (Nat.succ_pos n.succ) (le_of_lt (Nat.succ_lt_succ hi)) ≤
    (⟨_, interp_left_mem_I (Fraction (Nat.succ_pos n.succ) (Nat.succ_le_succ (Nat.zero_le n.succ))) t⟩ : I) := by sorry

alias «DirectedMap».«Dihomotopy».«spv_aux₁» := P2M_DirectedMap_Dihomotopy_spv_aux__4442c76220c9
