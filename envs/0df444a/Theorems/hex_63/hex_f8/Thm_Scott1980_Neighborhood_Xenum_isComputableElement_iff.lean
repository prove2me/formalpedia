-- Prove2me | Theorems.hex_63.hex_f8.Thm_Scott1980_Neighborhood_Xenum_isComputableElement_iff
-- name    : Scott1980.Neighborhood.Xenum_isComputableElement_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:50.983835+00:00
-- url     : https://prove2.me/theorems/63f86921-2c60-591d-9c10-742f9ec79635
-- title:
--   Neighborhood: Xenum is Computable Element iff
-- statement:
--   **Theorem 7.5 (Scott 1981, PRG-19) — computable elements = computable maps (choice-free).** For
--   the function-space enumeration `Xenum` built from a consistency char `gN`, an element `φ` has an r.e.
--   index set iff the corresponding approximable map `toApproxMap φ` is computable.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L1487-L1521
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L1487-L1521

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.Xenum_isComputableElement_iff (gN : ℕ → ℕ) (hgNp : Nat.Primrec gN)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty) (φ : (funSpace V₀ V₁).Element) :
    REPred (fun c => φ.mem (Xenum P₀ P₁ gN c)) ↔ IsComputableMap P₀ P₁ (toApproxMap φ) := by sorry
