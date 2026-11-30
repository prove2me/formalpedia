-- Prove2me | Theorems.hex_ab.hex_f6.Thm_Scott1980_Neighborhood_PeanoModel_peano_models_isomorphic
-- name    : Scott1980.Neighborhood.PeanoModel.peano_models_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:51:55.817153+00:00
-- url     : https://prove2.me/theorems/abf66439-2c20-5df9-9e73-1e5c1d29ed4f
-- title:
--   Peano Model: peano models isomorphic
-- statement:
--   **Theorem 4.6 (Scott 1981, PRG-19).** *All models of Peano's Axioms are isomorphic.* Between
--   any two models there is a bijection `e : N ≃ M` of the underlying sets that preserves the
--   structure: `e 0 = □` and `e (n⁺) = (e n)#`. The bijection is the least-fixed-point relation
--   `Graph`, which `exists_unique_right`/`exists_unique_left` show is a one-one correspondence; the
--   two structure equations are the constructors `Graph.base`/`Graph.step`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L136-L157
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L136-L157

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}

theorem Scott1980.Neighborhood.PeanoModel.peano_models_isomorphic (P : PeanoModel M) (Q : PeanoModel N) :
    ∃ e : M ≃ N, e P.zero = Q.zero ∧ ∀ m, e (P.succ m) = Q.succ (e m) := by sorry
