-- Prove2me | Theorems.hex_5e.hex_dd.Thm_Montgomery_SignOK_neg
-- name    : Montgomery.SignOK.neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:47:25.396669+00:00
-- url     : https://prove2.me/theorems/5eddc2a9-8d02-4952-ba07-c76dae0316a1
-- title:
--   Sign OK: neg
-- statement:
--   The Sign OK construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L132-L143
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L132-L143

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

theorem Montgomery.SignOK.neg {j : Fin r} {z : V → ℝ} {𝒜 : List ((Fin r → V) × ℝ)}
    {ℬ : List (V × V × ℝ)} (h : SignOK j (fun u => -z u) 𝒜 ℬ) :
    SignOK j z (negA 𝒜) (negB ℬ) := by sorry
