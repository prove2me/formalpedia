-- Prove2me | Theorems.hex_b7.hex_f8.Thm_Montgomery_splitValue_append
-- name    : Montgomery.splitValue_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:42:55.896336+00:00
-- url     : https://prove2.me/theorems/b7f80a7f-25cc-49cd-b4c9-7e6cfe74e285
-- title:
--   Montgomery: split Value append
-- statement:
--   The Montgomery construction uses the split Value append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L79-L83
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L79-L83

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

theorem Montgomery.splitValue_append (j : Fin r) (𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ))
    (ℬ₁ ℬ₂ : List (V × V × ℝ)) (u : V) :
    splitValue j (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) u = splitValue j 𝒜₁ ℬ₁ u + splitValue j 𝒜₂ ℬ₂ u := by sorry
