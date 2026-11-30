-- Prove2me | Theorems.hex_84.hex_5d.Thm_Montgomery_abs_eq_splitAbs
-- name    : Montgomery.abs_eq_splitAbs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:47:48.580822+00:00
-- url     : https://prove2.me/theorems/845dad2f-1ee9-4e1a-b291-1af3f1734c52
-- title:
--   Montgomery: abs eq split Abs
-- statement:
--   **(5.1).** All terms at `u` have the sign of `z u`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L165-L212
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L165-L212

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.abs_eq_splitAbs {j : Fin r} {z : V → ℝ} {𝒜 : List ((Fin r → V) × ℝ)}
    {ℬ : List (V × V × ℝ)} (hS : SignOK j z 𝒜 ℬ) {u : V} (hu : z u = splitValue j 𝒜 ℬ u) :
    |z u| = splitAbs j 𝒜 ℬ u := by sorry
