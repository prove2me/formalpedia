-- Prove2me | Theorems.hex_98.hex_d1.Thm_Nikodym_MultiQuad_conj_comp_conj
-- name    : Nikodym.MultiQuad.conj_comp_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:51.934392+00:00
-- url     : https://prove2.me/theorems/98d1f859-2470-5fd8-9712-037f93f35759
-- title:
--   Multi Quad: conj comp conj
-- statement:
--   Blueprint K02: `τ_ε ∘ τ_δ = τ_{εδ}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L279-L282
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L279-L282

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_comp_conj (r : Fin m → ℕ) (ε δ : Fin m → ℤˣ) :
    (conj r ε).comp (conj r δ) = conj r (ε * δ) := by sorry
