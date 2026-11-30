-- Prove2me | Theorems.hex_94.hex_55.Thm_Montgomery_abs_avg_le
-- name    : Montgomery.abs_avg_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:20:05.604101+00:00
-- url     : https://prove2.me/theorems/9455a590-4a10-4b0c-ae2d-d4ab3a868ce2
-- title:
--   Montgomery: abs avg le
-- statement:
--   An average of `#ℋ` weightings, each of absolute value at most `b A` at `K`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L95-L100
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L95-L100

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

theorem Montgomery.abs_avg_le {ℋ : Finset (Finset V)} (ψA : Finset V → Finset V → ℝ) (K : Finset V)
    (b : Finset V → ℝ) (hb : ∀ A ∈ ℋ, |ψA A K| ≤ b A) :
    |((#ℋ : ℝ)⁻¹ • ∑ A ∈ ℋ, ψA A) K| ≤ (#ℋ : ℝ)⁻¹ * ∑ A ∈ ℋ, b A := by sorry
