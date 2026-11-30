-- Prove2me | Theorems.hex_c6.hex_d9.Thm_countable_resonant_radii
-- name    : countable_resonant_radii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:43:04.703719+00:00
-- url     : https://prove2.me/theorems/c6d91dfb-9239-548b-8db4-33fa3447f6a7
-- title:
--   countable resonant radii: countable resonant radii
-- statement:
--   The resonant radii form a countable set.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3072-L3087
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3072-L3087

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem countable_resonant_radii (F : ℂ → ℂ) (U : Set ℂ)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    (k : ℝ) :
    {r ∈ Ioc (0 : ℝ) 1 | ∃ j : ℕ, 1 ≤ j ∧
      dirichletEigenvalue (F '' ball 0 r) j = ENNReal.ofReal (k ^ 2)}.Countable := by sorry
