-- Prove2me | Theorems.hex_52.hex_09.Thm_kyFan_smul
-- name    : kyFan_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:46:20.538592+00:00
-- url     : https://prove2.me/theorems/5209261c-ecc2-48a6-96b2-62c2d0fd412b
-- title:
--   ky Fan smul: ky Fan smul
-- statement:
--   Positive homogeneity `Φ_m(cA) = c Φ_m(A)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L281-L283
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L281-L283

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kyFan_smul (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) :
    kyFan m ((c : ℂ) • A) = ENNReal.ofReal c * kyFan m A := by sorry
