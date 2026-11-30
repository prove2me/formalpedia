-- Prove2me | Theorems.hex_a0.hex_18.Thm_Scott1980_Neighborhood_D_X_cons_computable
-- name    : Scott1980.Neighborhood.D_X_cons_computable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:59.896716+00:00
-- url     : https://prove2.me/theorems/a018b04d-f5a5-531f-8adc-32a29aab045a
-- title:
--   Neighborhood: D X cons computable
-- statement:
--   **Theorem 8.8(c), Part 4 of 6, second half (`cons_computable`).** `D_X`-consistency is
--   `P.cons_computable` composed with the same primitive-recursive `myFoldCode`-pair reindex, via the
--   equivalence `D_X_cons_iff`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88k.lean#L110-L122
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88k.lean#L110-L122

import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)

theorem Scott1980.Neighborhood.D_X_cons_computable {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m)
    (hqCharp : Nat.Primrec qChar) (hconsp : Nat.Primrec cons) :
    RecDecidable₂ (fun c₁ c₂ =>
      ∃ k, D_X P qChar cons k ⊆ D_X P qChar cons c₁ ∩ D_X P qChar cons c₂) := by sorry
