-- Prove2me | Theorems.hex_a6.hex_81.Thm_Montgomery_splitValue_neg
-- name    : Montgomery.splitValue_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:43:26.936342+00:00
-- url     : https://prove2.me/theorems/a6813ec2-95eb-4040-9f0c-0d23de751204
-- title:
--   Montgomery: split Value neg
-- statement:
--   The Montgomery construction uses the split Value neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L90-L103
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L90-L103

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

theorem Montgomery.splitValue_neg (j : Fin r) (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ))
    (u : V) : splitValue j (negA 𝒜) (negB ℬ) u = -splitValue j 𝒜 ℬ u := by sorry
