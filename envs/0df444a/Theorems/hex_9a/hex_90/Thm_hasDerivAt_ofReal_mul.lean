-- Prove2me | Theorems.hex_9a.hex_90.Thm_hasDerivAt_ofReal_mul
-- name    : hasDerivAt_ofReal_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:50:39.528349+00:00
-- url     : https://prove2.me/theorems/9a90b217-b631-51a5-8b3d-d1f7ec8a70db
-- title:
--   has Deriv At of Real mul: has Deriv At of Real mul
-- statement:
--   The has Deriv At of Real mul construction uses the has Deriv At of Real mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1673-L1675
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1673-L1675

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem hasDerivAt_ofReal_mul (e : ℂ) (ρ : ℝ) :
    HasDerivAt (fun ρ : ℝ => (ρ : ℂ) * e) e ρ := by sorry
