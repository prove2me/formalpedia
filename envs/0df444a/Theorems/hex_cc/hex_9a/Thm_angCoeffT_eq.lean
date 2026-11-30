-- Prove2me | Theorems.hex_cc.hex_9a.Thm_angCoeffT_eq
-- name    : angCoeffT_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:26.389919+00:00
-- url     : https://prove2.me/theorems/cc9a2c97-5cf4-5a31-8efd-df499e0f8637
-- title:
--   ang Coeff T eq: ang Coeff T eq
-- statement:
--   The ang Coeff T eq construction uses the ang Coeff T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2418-L2444
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2418-L2444

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {g : ℂ → ℂ}

theorem angCoeffT_eq (hg : IsHelmholtzOn k g (ball 0 R)) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) (m : ℤ) :
    angCoeffT g m ρ = m * I / ρ * angCoeff g m ρ := by sorry
