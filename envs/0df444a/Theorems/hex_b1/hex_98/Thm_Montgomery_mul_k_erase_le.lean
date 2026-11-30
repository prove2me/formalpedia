-- Prove2me | Theorems.hex_b1.hex_98.Thm_Montgomery_mul_k_erase_le
-- name    : Montgomery.mul_k_erase_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:24.545526+00:00
-- url     : https://prove2.me/theorems/b19821a3-fc1a-43fe-93fb-6e1c6000ffab
-- title:
--   Montgomery: mul k erase le
-- statement:
--   **Proposition 3.2, upper half.** For `δ ≤ 1/(2r)`, `n · k_{I∖{i}} ≤ (1 + 2δr) k_I`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L255-L288
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L255-L288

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

theorem Montgomery.mul_k_erase_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδ : δ * r ≤ 1 / 2)
    (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    (n : ℝ) * k G part (I.erase i) ≤ (1 + 2 * δ * r) * k G part I := by sorry
