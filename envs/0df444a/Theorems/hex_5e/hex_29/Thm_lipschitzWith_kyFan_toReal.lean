-- Prove2me | Theorems.hex_5e.hex_29.Thm_lipschitzWith_kyFan_toReal
-- name    : lipschitzWith_kyFan_toReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:19:50.042108+00:00
-- url     : https://prove2.me/theorems/5e296129-eb81-5d55-8116-0353b7e05233
-- title:
--   lipschitz With ky Fan to Real: lipschitz With ky Fan to Real
-- statement:
--   `A ↦ Φ_m(A)` is `m`-Lipschitz in operator norm.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2893-L2900
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2893-L2900

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem lipschitzWith_kyFan_toReal (m : ℕ) :
    LipschitzWith (m : ℝ≥0) (fun A : E →L[ℂ] E => (kyFan m A).toReal) := by sorry
