-- Prove2me | Theorems.hex_ac.hex_25.Thm_Nikodym_MultiQuad_sqrt_notMem_radSpan
-- name    : Nikodym.MultiQuad.sqrt_notMem_radSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:35.009801+00:00
-- url     : https://prove2.me/theorems/ac25eede-6cd7-5b2c-b92f-4bf9210d397f
-- title:
--   Multi Quad: sqrt not Mem rad Span
-- statement:
--   Blueprint K01 (strengthened induction hypothesis): if `s` is admissible and `r > 1` is
--   squarefree and coprime to every element of `s`, then `√r ∉ L s`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L184-L243
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L184-L243

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.sqrt_notMem_radSpan (s : Finset ℕ) :
    Admissible s → ∀ r : ℕ, 1 < r → Squarefree r → (∀ a ∈ s, Nat.Coprime r a) →
      Real.sqrt r ∉ radSpan s := by sorry
