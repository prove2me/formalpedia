-- Prove2me | Theorems.hex_6b.hex_ba.Thm_Nikodym_isNikodym_univ_sdiff_piFinset
-- name    : Nikodym.isNikodym_univ_sdiff_piFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:36:42.219324+00:00
-- url     : https://prove2.me/theorems/6bba7b67-d6fb-586e-8839-2202645d533a
-- title:
--   Nikodym: is Nikodym univ sdiff pi Finset
-- statement:
--   Blueprint P01: if every point of the product `Fintype.piFinset P` has a direction whose
--   punctured line misses the product, then the complement is a Nikodym set. Points already outside
--   the product are handled by a coordinate-preserving direction `Pi.single k 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/ProductCriterion.lean#L23-L43
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/ProductCriterion.lean#L23-L43

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
set_option autoImplicit true
open Nikodym
open scoped Classical

theorem Nikodym.isNikodym_univ_sdiff_piFinset {F : Type*} [Field F] [Fintype F] {h : ℕ} (hh : 2 ≤ h)
    (P : Fin h → Finset F)
    (hP : ∀ u ∈ Fintype.piFinset P, ∃ v : Fin h → F, v ≠ 0 ∧
      ∀ t : F, t ≠ 0 → u + t • v ∉ Fintype.piFinset P) :
    IsNikodym (Finset.univ \ Fintype.piFinset P) := by sorry
