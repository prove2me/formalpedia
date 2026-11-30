-- Prove2me | Theorems.hex_66.hex_2f.Thm_Scott1980_Neighborhood_fixMap_isComputable
-- name    : Scott1980.Neighborhood.fixMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:20.46391+00:00
-- url     : https://prove2.me/theorems/662f50c3-953a-462c-aceb-7e37cb060059
-- title:
--   Neighborhood: fix Map is Computable
-- statement:
--   **Theorem 7.6 (Scott 1981, PRG-19) — `fix` is computable (choice-free).** For any effectively
--   given domain `𝒟` (here a computable presentation `P` of `V`, together with the function-space
--   consistency/inclusion/equality chars of Theorem 7.5), the combinator `fix : (𝒟 → 𝒟) → 𝒟` is
--   computable: its neighbourhood relation is the recursively-enumerable existential `∃ chain` over the
--   decidable least-map step relation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L332-L389
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L332-L389

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.fixMap_isComputable
    (gN incl eq : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P P (decodeList c))
      : Set (ApproximableMap V V)).Nonempty) (hgNp : Nat.Primrec gN)
    (hincl : ∀ s, incl s = 1 ↔ P.X s.unpair.1 ⊆ P.X s.unpair.2) (hinclp : Nat.Primrec incl)
    (heq : ∀ s, eq s = 1 ↔ P.X s.unpair.1 = P.X s.unpair.2) (heqp : Nat.Primrec eq) :
    IsComputableMap
      (funPresentation P P gN incl incl eq hgN hgNp hincl hinclp hincl hinclp heq heqp) P
      (fixMap V) := by sorry
