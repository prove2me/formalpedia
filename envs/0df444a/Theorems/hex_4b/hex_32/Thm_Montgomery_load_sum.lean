-- Prove2me | Theorems.hex_4b.hex_32.Thm_Montgomery_load_sum
-- name    : Montgomery.load_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:36.673496+00:00
-- url     : https://prove2.me/theorems/4b3206bb-502c-51f1-bbd5-82d1d7a823cd
-- title:
--   Montgomery: load sum
-- statement:
--   The Montgomery construction uses the load sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L73-L76
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L73-L76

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

theorem Montgomery.load_sum {ι : Type*} (s : Finset ι) (ψ : ι → Finset V → ℝ) (p q : V) :
    load r G (∑ i ∈ s, ψ i) p q = ∑ i ∈ s, load r G (ψ i) p q := by sorry
