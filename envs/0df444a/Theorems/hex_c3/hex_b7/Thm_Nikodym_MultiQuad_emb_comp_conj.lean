-- Prove2me | Theorems.hex_c3.hex_b7.Thm_Nikodym_MultiQuad_emb_comp_conj
-- name    : Nikodym.MultiQuad.emb_comp_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:53:43.662135+00:00
-- url     : https://prove2.me/theorems/c3b7a481-3103-5585-8c15-dab3a96192ad
-- title:
--   Multi Quad: emb comp conj
-- statement:
--   Blueprint K02: `σ_ε = σ₁ ∘ τ_ε`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L268-L271
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L268-L271

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.emb_comp_conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    (emb r 1).comp (conj r ε) = emb r ε := by sorry
