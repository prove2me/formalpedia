-- Prove2me | Theorems.hex_82.hex_b8.Thm_P2M_DirectedMap_Dihomotopy_spv_aux__coed_c950f0240393
-- name    : P2M_DirectedMap_Dihomotopy_spv_aux__coed_c950f0240393
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:41.476472+00:00
-- url     : https://prove2.me/theorems/82b81aff-c9a0-51e9-ac1a-d5372979554d
-- title:
--   P2 M Directed Map Dihomotopy spv aux  coed c950f0240393: P2 M Directed Map Dihomotopy spv aux  coed c950f0240393
-- statement:
--   If `i/(n+1) ≤ t`, then `(i+1)/(n+2) ≤ (σ q) * t + q`, where `q = 1/(n+2)`
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L202-L227
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L202-L227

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

theorem P2M_DirectedMap_Dihomotopy_spv_aux__coed_c950f0240393 {t : ℝ} {n i : ℕ} (_ : i < n.succ) (ht : (i : ℝ)/(n.succ : ℝ) ≤ t) :
    (i+1 : ℝ) / (n+2 : ℝ) ≤ (1 - 1/(n+1+1)) * t + (1/(n+1+1)) := by sorry

alias «DirectedMap».«Dihomotopy».«spv_aux₁_coed» := P2M_DirectedMap_Dihomotopy_spv_aux__coed_c950f0240393
