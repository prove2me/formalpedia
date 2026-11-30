-- Prove2me | Theorems.hex_7a.hex_3f.Thm_Nikodym_MultiQuad_mono_span
-- name    : Nikodym.MultiQuad.mono_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:27.55006+00:00
-- url     : https://prove2.me/theorems/7a3f71fc-48fa-589e-b827-7f1b72ce6e8f
-- title:
--   Multi Quad: mono span
-- statement:
--   Blueprint K02: the family `{mono S}` spans `𝒪_r` as a `ℤ`-module.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L111-L124
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L111-L124

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.mono_span (r : Fin m → ℕ) :
    Submodule.span ℤ (Set.range (mono r)) = ⊤ := by sorry
