-- Prove2me | Theorems.hex_ab.hex_99.Thm_Montgomery_exists_fracDecomp_large
-- name    : Montgomery.exists_fracDecomp_large
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:08:21.477944+00:00
-- url     : https://prove2.me/theorems/ab990ed9-8471-4f37-8725-c8162d61df6a
-- title:
--   Montgomery: exists frac Decomp large
-- statement:
--   **Theorem 1.1, large case.**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L248-L457
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L248-L457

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
set_option maxHeartbeats 4000000

theorem Montgomery.exists_fracDecomp_large (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hdiv : Divisible G part)
    (hbig : 10 ^ 6 * r ^ 3 ≤ n) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by sorry
