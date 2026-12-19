-- Prove2me | Theorems.hex_a1.hex_a4.Thm_EFXMenus_coverage
-- name    : EFXMenus.coverage
-- status  : Open
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T09:38:14.114007+00:00
-- url     : https://prove2.me/theorems/a1a48810-1d24-5c61-aa02-63f65653fa1d
-- title:
--   Menu coverage for nine and ten goods
-- statement:
--   For nine or ten goods, take three nonnegative additive rows, the first two each using at most two distinct weights. There exists a closed menu of complete allocations passing every comparison by the first three agents. This is the coverage obligation underlying the two certificate streams.
-- source:
--   EFX for four agents and up to ten goods with two bivalued agents, Section 3, completion of Theorem 1 and Table 1

import Definitions.hex_c7.hex_cb.Def_EFXMenusModel
open EFXMenus

theorem EFXMenus.coverage (m : ℕ) (hm : m = 9 ∨ m = 10)
    (w : Profile m) (hn : ∀ i g, 0 ≤ w i g) (h₀ : Bi (w 0)) (h₁ : Bi (w 1)) :
    ∃ S : Finset (Allocation m), Closed S ∧ ∀ A ∈ S, Partition A ∧
      ∀ i : Fin 3, Test A i.castSucc (Add (w i)) := by sorry
