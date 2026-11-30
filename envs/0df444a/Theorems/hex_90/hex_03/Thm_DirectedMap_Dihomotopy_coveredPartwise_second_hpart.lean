-- Prove2me | Theorems.hex_90.hex_03.Thm_DirectedMap_Dihomotopy_coveredPartwise_second_hpart
-- name    : DirectedMap.Dihomotopy.coveredPartwise_second_hpart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:34:25.945461+00:00
-- url     : https://prove2.me/theorems/900364b4-baac-540f-b3d0-a3186b9e0db1
-- title:
--   Dihomotopy: covered Partwise second hpart
-- statement:
--   If `F` is `n × (m+1)`-covered, then the second part of `F`, split at at `T = 1/(n+1)` is `n × m`-covered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L361-L370
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L361-L370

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

theorem DirectedMap.Dihomotopy.coveredPartwise_second_hpart {f g : D(I, X)} {F : Dihomotopy f g} {hX : X₀ ∪ X₁ = univ} {n m : ℕ}
  (hF : coveredPartwise hX F n m.succ) :
    coveredPartwise hX (SplitDihomotopy.SecondPartHorizontallyDihomotopy F
      (Fraction.ofPos (Nat.succ_pos m.succ))) n m := by sorry
