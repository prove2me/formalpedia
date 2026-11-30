-- Prove2me | Theorems.hex_9d.hex_4a.Thm_Montgomery_SignOK_append
-- name    : Montgomery.SignOK.append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:44:28.017522+00:00
-- url     : https://prove2.me/theorems/9d4afc62-36cd-46c0-a3cf-a4e26e6deddc
-- title:
--   Sign OK: append
-- statement:
--   The Sign OK construction uses the append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L114-L121
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L114-L121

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

theorem Montgomery.SignOK.append {j : Fin r} {z : V → ℝ} {𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ)}
    {ℬ₁ ℬ₂ : List (V × V × ℝ)} (h₁ : SignOK j z 𝒜₁ ℬ₁) (h₂ : SignOK j z 𝒜₂ ℬ₂) :
    SignOK j z (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) := by sorry
