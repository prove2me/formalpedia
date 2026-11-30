-- Prove2me | Theorems.hex_8e.hex_3b.Thm_Montgomery_sum_cliqueBound_le
-- name    : Montgomery.sum_cliqueBound_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:06:05.946316+00:00
-- url     : https://prove2.me/theorems/8e3b6bb0-f3c4-49e7-82da-3c9073d2ae41
-- title:
--   Montgomery: sum clique Bound le
-- statement:
--   The total change of the weight of a clique `K'` over all the weightings of Lemma 5.6.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L128-L200
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L128-L200

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.sum_cliqueBound_le {n : ℕ} (hG : IsPartite G part) (hn : 0 < n)
    (hk : (0 : ℝ) < k G part univ)
    (hz2 : ∀ x y, G.Adj x y → (zPair r G x y : ℝ) ≤ 2 * (k G part univ / n ^ 2))
    (hv2 : ∀ x, (zVert r G x : ℝ) ≤ 2 * (k G part univ / n))
    {K' : Finset V} (hK' : K' ∈ G.cliqueFinset r) :
    ∑ K ∈ G.cliqueFinset r, cliqueBound G part n K K' ≤ 31000 * n ^ 2 * r ^ 2 := by sorry
