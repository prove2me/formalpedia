-- Prove2me | Theorems.hex_c0.hex_97.Thm_Montgomery_disjoint_of_disjoint_image
-- name    : Montgomery.disjoint_of_disjoint_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:32:04.947399+00:00
-- url     : https://prove2.me/theorems/c097fdc1-8765-4e0a-bd6d-6860fabcc780
-- title:
--   Montgomery: disjoint of disjoint image
-- statement:
--   The Montgomery construction uses the disjoint of disjoint image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L77-L81
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L77-L81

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

theorem Montgomery.disjoint_of_disjoint_image {s t : Finset V}
    (h : Disjoint (s.image part) (t.image part)) : Disjoint s t := by sorry
