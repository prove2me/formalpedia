-- Prove2me | Theorems.hex_8a.hex_bb.Thm_UnitaryProducts_finiteSpectralDistance_eq_margin
-- name    : UnitaryProducts.finiteSpectralDistance_eq_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:16:24.551863+00:00
-- url     : https://prove2.me/theorems/8abb7c6a-4fdc-5a31-bd58-d018a81c2cc6
-- title:
--   Unitary Products: finite Spectral Distance eq margin
-- statement:
--   Finite set distance is exactly the margin from a tight hull when the other spectrum is exterior.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L60-L70
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L60-L70

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.finiteSpectralDistance_eq_margin (ev ev' : Fin d → ℝ)
    (S R : Finset (Fin d)) (hS : S.Nonempty) (hR : R.Nonempty) {m r : ℝ}
    (hin : ∀ i ∈ S, |ev i - m| ≤ r)
    (hleft : ∃ i ∈ S, ev i = m - r) (hright : ∃ i ∈ S, ev i = m + r)
    (hout : ∀ j ∈ R, r ≤ |ev' j - m|) :
    finiteSpectralDistance ev ev' S R hS hR = R.inf' hR (fun j ↦ |ev' j-m|-r) := by sorry
