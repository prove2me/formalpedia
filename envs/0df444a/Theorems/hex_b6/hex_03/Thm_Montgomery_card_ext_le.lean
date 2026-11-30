-- Prove2me | Theorems.hex_b6.hex_03.Thm_Montgomery_card_ext_le
-- name    : Montgomery.card_ext_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:32:32.616047+00:00
-- url     : https://prove2.me/theorems/b603c6fc-6dcb-4001-94ad-0031027003ac
-- title:
--   Montgomery: card ext le
-- statement:
--   The Montgomery construction uses the card ext le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L239-L242
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L239-L242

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

theorem Montgomery.card_ext_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (t : Finset V) (i : Fin r) :
    #(ext G part t i) ≤ n := by sorry
