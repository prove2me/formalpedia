-- Prove2me | Theorems.hex_62.hex_fa.Thm_Montgomery_total_sum
-- name    : Montgomery.total_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:43.818983+00:00
-- url     : https://prove2.me/theorems/62fa9b18-8be2-5dfc-acff-e58f7cadd019
-- title:
--   Montgomery: total sum
-- statement:
--   The Montgomery construction uses the total sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L115-L118
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L115-L118

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.total_sum {ι : Type*} (s : Finset ι) (ψ : ι → Finset V → ℝ) :
    total r G (∑ i ∈ s, ψ i) = ∑ i ∈ s, total r G (ψ i) := by sorry
