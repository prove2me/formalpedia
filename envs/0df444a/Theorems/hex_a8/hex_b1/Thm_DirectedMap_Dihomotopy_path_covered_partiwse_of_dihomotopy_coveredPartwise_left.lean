-- Prove2me | Theorems.hex_a8.hex_b1.Thm_DirectedMap_Dihomotopy_path_covered_partiwse_of_dihomotopy_coveredPartwise_left
-- name    : DirectedMap.Dihomotopy.path_covered_partiwse_of_dihomotopy_coveredPartwise_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:50.963301+00:00
-- url     : https://prove2.me/theorems/a8b14962-ff1c-5341-8ba4-b41e7acbf602
-- title:
--   Dihomotopy: path covered partiwse of dihomotopy covered Partwise left
-- statement:
--   If `F : f ∼ g` is a dihomotopy of directed maps, and `F` is `n × m`-covered, then `f` is `m`-covered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L78-L89
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L78-L89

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

theorem DirectedMap.Dihomotopy.path_covered_partiwse_of_dihomotopy_coveredPartwise_left {F : Dihomotopy f g} {hX : X₀ ∪ X₁ = univ}
  {n m : ℕ} (hF : coveredPartwise hX F n m) :
    Dipath.covered_partwise hX (Dipath.of_directedMap f) m := by sorry
