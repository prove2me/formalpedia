-- Prove2me | Theorems.hex_57.hex_e0.Thm_Montgomery_SplitOK_neg
-- name    : Montgomery.SplitOK.neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:44:55.081579+00:00
-- url     : https://prove2.me/theorems/57e0926f-e302-490d-87e3-fed12c16f31e
-- title:
--   Split OK: neg
-- statement:
--   The Split OK construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L123-L130
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L123-L130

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

theorem Montgomery.SplitOK.neg {v : V} {j : Fin r} {𝒜 : List ((Fin r → V) × ℝ)} {ℬ : List (V × V × ℝ)}
    (h : SplitOK G part v j 𝒜 ℬ) : SplitOK G part v j (negA 𝒜) (negB ℬ) := by sorry
