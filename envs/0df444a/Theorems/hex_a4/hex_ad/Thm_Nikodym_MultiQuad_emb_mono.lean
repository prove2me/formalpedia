-- Prove2me | Theorems.hex_a4.hex_ad.Thm_Nikodym_MultiQuad_emb_mono
-- name    : Nikodym.MultiQuad.emb_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:20:59.907244+00:00
-- url     : https://prove2.me/theorems/a4ad7894-47cb-4775-975e-5d2e40ba1fce
-- title:
--   Multi Quad: emb mono
-- statement:
--   Blueprint K02: `σ_ε(mono S) = ε_S √r_S`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L226-L230
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L226-L230

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.emb_mono (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    emb r ε (mono r S) = sgn ε S * Real.sqrt (∏ j ∈ S, (r j : ℝ)) := by sorry
