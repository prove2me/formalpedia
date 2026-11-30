-- Prove2me | Theorems.hex_cf.hex_79.Thm_Montgomery_k_le_mul_k_erase
-- name    : Montgomery.k_le_mul_k_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:10.692225+00:00
-- url     : https://prove2.me/theorems/cf79fab7-b3b3-489c-8cce-5379ce5a8285
-- title:
--   Montgomery: k le mul k erase
-- statement:
--   **Proposition 3.2, lower half.** `k_I ≤ n · k_{I∖{i}}`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L245-L252
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L245-L252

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

theorem Montgomery.k_le_mul_k_erase {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (I : Finset (Fin r))
    {i : Fin r} (hi : i ∈ I) : (k G part I : ℝ) ≤ n * k G part (I.erase i) := by sorry
