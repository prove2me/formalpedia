-- Prove2me | Theorems.hex_5a.hex_0b.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__coed_2a6ef3d1763e
-- name    : P2M_DirectedMap_Dihomotopy_spv_aux__coed_2a6ef3d1763e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:47.499262+00:00
-- url     : https://prove2.me/theorems/5a0b60c5-7b07-5216-9adc-a2eb1dbe1971
-- title:
--   P2 M Directed Map Dihomotopy spv aux  coed 2a6ef3d1763e: P2 M Directed Map Dihomotopy spv aux  coed 2a6ef3d1763e
-- statement:
--   If `t ≤ (i+1)/(n+1)`, then `(σ q) * t + q ≤ (i+2)/(n+2)`, where `q = 1/(n+2)`
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L244-L259
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L244-L259

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}

theorem P2M_DirectedMap_Dihomotopy_spv_aux__coed_2a6ef3d1763e {t : ℝ} {n i : ℕ} (_ : i < n.succ) (ht₀ : 0 ≤ t) (ht : t ≤ (i.succ : ℝ)/(n.succ : ℝ)) :
    (1 - 1/(n+1+1 : ℝ)) * t + (1/(n+1+1 : ℝ)) ≤ (i+2 : ℝ) / (n+2 : ℝ) := by sorry

alias «DirectedMap».«Dihomotopy».«spv_aux₂_coed» := P2M_DirectedMap_Dihomotopy_spv_aux__coed_2a6ef3d1763e
