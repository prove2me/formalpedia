-- Prove2me | Theorems.hex_90.hex_90.Thm_Montgomery_abs_zPair_sub_le
-- name    : Montgomery.abs_zPair_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:53:06.550162+00:00
-- url     : https://prove2.me/theorems/909025c0-bf54-4c99-9ca3-3dbb982a02c2
-- title:
--   Montgomery: abs z Pair sub le
-- statement:
--   **Lemma 3.3.** For `δ ≤ 1/(8r)` and every edge `xy`,
--   `|z_{xy} − k/n²| ≤ 9δr · k/n²`, `k = k_{[r]}`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L423-L581
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L423-L581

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

theorem Montgomery.abs_zPair_sub_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hr : 3 ≤ r)
    (hδ : δ * (8 * r) ≤ 1) (hn : 0 < n) {x y : V} (hxy : G.Adj x y) :
    |(zPair r G x y : ℝ) - k G part univ / n ^ 2| ≤
      9 * δ * r * (k G part univ / n ^ 2) := by sorry
