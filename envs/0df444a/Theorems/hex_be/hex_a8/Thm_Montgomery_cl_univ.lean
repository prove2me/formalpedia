-- Prove2me | Theorems.hex_be.hex_a8.Thm_Montgomery_cl_univ
-- name    : Montgomery.cl_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:31:36.717802+00:00
-- url     : https://prove2.me/theorems/bea8e598-1d81-4236-a436-a4c841bbb4d8
-- title:
--   Montgomery: cl univ
-- statement:
--   The `r`-cliques are the cliques of `cl univ`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L150-L153
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L150-L153

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.cl_univ (hG : IsPartite G part) : cl G part univ = G.cliqueFinset r := by sorry
