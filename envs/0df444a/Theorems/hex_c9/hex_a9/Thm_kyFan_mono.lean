-- Prove2me | Theorems.hex_c9.hex_a9.Thm_kyFan_mono
-- name    : kyFan_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:45:15.172746+00:00
-- url     : https://prove2.me/theorems/c9a9cb0b-e047-51a6-a44d-78e8fcbce986
-- title:
--   ky Fan mono: ky Fan mono
-- statement:
--   `Φ_m` is monotone in `m`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L268-L269
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L268-L269

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kyFan_mono {m m' : ℕ} (h : m ≤ m') (A : E →L[ℂ] E) : kyFan m A ≤ kyFan m' A := by sorry
