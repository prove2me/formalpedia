-- Prove2me | Theorems.hex_55.hex_e8.Thm_DirectedMap_Dihomotopy_coveredPartwise_first_hpart
-- name    : DirectedMap.Dihomotopy.coveredPartwise_first_hpart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:34:16.016696+00:00
-- url     : https://prove2.me/theorems/55e800f3-85c4-544e-979d-59ca3a23e758
-- title:
--   Dihomotopy: covered Partwise first hpart
-- statement:
--   If `F` is `n × (m+1)`-covered, then the first part of `F`, split at `T = 1/(m+2)`, is `n × 0`-covered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L328-L338
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L328-L338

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

theorem DirectedMap.Dihomotopy.coveredPartwise_first_hpart {f g : D(I, X)} {F : Dihomotopy f g} {hX : X₀ ∪ X₁ = univ} {n m : ℕ}
  (hF : coveredPartwise hX F n m.succ) :
    coveredPartwise hX (SplitDihomotopy.FirstPartHorizontallyDihomotopy F
      (Fraction.ofPos (Nat.succ_pos m.succ))) n 0 := by sorry
