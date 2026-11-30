-- Prove2me | Theorems.hex_bb.hex_5a.Thm_Auto_thetaTOffcenter_two_small
-- name    : Auto.thetaTOffcenter_two_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:05.907495+00:00
-- url     : https://prove2.me/theorems/bb5ad38c-b0f9-588b-bb7f-24d084a3274b
-- title:
--   Auto: theta TOffcenter two small
-- statement:
--   The Auto construction uses the theta TOffcenter two small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L564-L652
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L564-L652

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.thetaTOffcenter_two_small (R v₀ v₁ : ℝ) (hR : 0 < R) (hRtwo : 2 ≤ R)
    (h₀ : ¬ 3 * R ≤ |v₀|) (h₁ : ¬ 3 * R ≤ |v₁|) :
    Real.rpow R (-(1 / 2 : ℝ)) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
      133 * (Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
        Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by sorry
