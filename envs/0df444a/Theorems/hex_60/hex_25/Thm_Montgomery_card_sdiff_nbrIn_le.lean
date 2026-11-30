-- Prove2me | Theorems.hex_60.hex_25.Thm_Montgomery_card_sdiff_nbrIn_le
-- name    : Montgomery.card_sdiff_nbrIn_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:37:25.594507+00:00
-- url     : https://prove2.me/theorems/60255358-d754-4174-ab66-7a14ca03a1e7
-- title:
--   Montgomery: card sdiff nbr In le
-- statement:
--   At most `δn` vertices of part `l` are not adjacent to `v`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L58-L63
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L58-L63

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

theorem Montgomery.card_sdiff_nbrIn_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (v : V) (l : Fin r)
    (hl : l ≠ part v) : (#(P part l \ nbrIn G part v l) : ℝ) ≤ δ * n := by sorry
