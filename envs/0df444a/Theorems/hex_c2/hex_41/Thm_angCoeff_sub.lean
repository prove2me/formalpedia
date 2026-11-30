-- Prove2me | Theorems.hex_c2.hex_41.Thm_angCoeff_sub
-- name    : angCoeff_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:24.501313+00:00
-- url     : https://prove2.me/theorems/c241cd5f-6d8f-55c5-8465-031d258b6bda
-- title:
--   ang Coeff sub: ang Coeff sub
-- statement:
--   The ang Coeff sub construction uses the ang Coeff sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2390-L2399
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2390-L2399

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem angCoeff_sub {R : ℝ} {f g : ℂ → ℂ} (hf : ContinuousOn f (ball 0 R))
    (hg : ContinuousOn g (ball 0 R)) (m : ℤ) {ρ : ℝ} (hρ : |ρ| < R) :
    angCoeff (fun z => f z - g z) m ρ = angCoeff f m ρ - angCoeff g m ρ := by sorry
