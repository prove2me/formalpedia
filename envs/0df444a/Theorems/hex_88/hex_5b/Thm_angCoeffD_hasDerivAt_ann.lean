-- Prove2me | Theorems.hex_88.hex_5b.Thm_angCoeffD_hasDerivAt_ann
-- name    : angCoeffD_hasDerivAt_ann
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:04.508544+00:00
-- url     : https://prove2.me/theorems/885ba1eb-9a32-5ba5-bb42-054076d931f4
-- title:
--   ang Coeff D has Deriv At ann: ang Coeff D has Deriv At ann
-- statement:
--   The ang Coeff D has Deriv At ann construction uses the ang Coeff D has Deriv At ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2840-L2864
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2840-L2864

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}

theorem angCoeffD_hasDerivAt_ann (hψ : IsHelmholtzOn k ψ (annulus a b)) (n : ℤ) {ρ : ℝ}
    (ha : 0 ≤ a) (hρ : ρ ∈ Ioo a b) : HasDerivAt (angCoeffD ψ n) (angCoeffD2 ψ n ρ) ρ := by sorry
