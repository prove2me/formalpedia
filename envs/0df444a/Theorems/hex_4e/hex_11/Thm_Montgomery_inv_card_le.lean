-- Prove2me | Theorems.hex_4e.hex_11.Thm_Montgomery_inv_card_le
-- name    : Montgomery.inv_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:20:06.303506+00:00
-- url     : https://prove2.me/theorems/4e1162ae-3427-4923-89f3-a2833d367232
-- title:
--   Montgomery: inv card le
-- statement:
--   The Montgomery construction uses the inv card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L102-L105
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L102-L105

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.inv_card_le {ℋ : Finset (Finset V)} {a : ℝ} (ha : 0 < a) (h : a ≤ #ℋ) :
    (#ℋ : ℝ)⁻¹ ≤ 1 / a := by sorry
