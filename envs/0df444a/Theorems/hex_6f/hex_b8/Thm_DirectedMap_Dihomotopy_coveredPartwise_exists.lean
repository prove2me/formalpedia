-- Prove2me | Theorems.hex_6f.hex_b8.Thm_DirectedMap_Dihomotopy_coveredPartwise_exists
-- name    : DirectedMap.Dihomotopy.coveredPartwise_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:37.92301+00:00
-- url     : https://prove2.me/theorems/6fb88eaf-7917-5468-a4fd-46daa7f95476
-- title:
--   Dihomotopy: covered Partwise exists
-- statement:
--   If `F : f ∼ g` is a dihomotopy of directed maps, there exist `n m : ℕ` such that `F` is `n × m`-covered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L131-L162
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L131-L162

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

theorem DirectedMap.Dihomotopy.coveredPartwise_exists (F : Dihomotopy f g) (hX : X₀ ∪ X₁ = univ) (X₀_open : IsOpen X₀) (X₁_open : IsOpen X₁) :
    ∃ (n m : ℕ), coveredPartwise hX F n m := by sorry
