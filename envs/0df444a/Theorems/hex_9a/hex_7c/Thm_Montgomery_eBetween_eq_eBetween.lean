-- Prove2me | Theorems.hex_9a.hex_7c.Thm_Montgomery_eBetween_eq_eBetween
-- name    : Montgomery.eBetween_eq_eBetween
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:58.081281+00:00
-- url     : https://prove2.me/theorems/9a7cbb71-4290-505d-ab32-954cd9174187
-- title:
--   Montgomery: e Between eq e Between
-- statement:
--   By divisibility, any two parts span the same number of edges.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L57-L64
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L57-L64

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.eBetween_eq_eBetween (hdiv : Divisible G part) {i j i' j' : Fin r} (hij : i ≠ j)
    (hij' : i' ≠ j') : eBetween G part i j = eBetween G part i' j' := by sorry
