-- Prove2me | Theorems.hex_a2.hex_9f.Thm_Nikodym_Scaffold_mem_ptSet
-- name    : Nikodym.Scaffold.mem_ptSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:04:00.779103+00:00
-- url     : https://prove2.me/theorems/a29f389c-e215-5c9a-b0db-2bba89d03a4b
-- title:
--   Scaffold: mem pt Set
-- statement:
--   Blueprint T01: membership in the product set.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L107-L112
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L107-L112

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}
variable [DecidableEq F]

theorem Nikodym.Scaffold.mem_ptSet {A : Finset R} {B : Finset (Fin k → R)} {u : Fin (k + 1) → F} :
    u ∈ ptSet φ n q k A B ↔
      (∀ i : Fin k, u (Fin.castSucc i) ∈ A.image φ) ∧
        u (Fin.last k) ∈ B.image (φ ∘ base n q k) := by sorry
