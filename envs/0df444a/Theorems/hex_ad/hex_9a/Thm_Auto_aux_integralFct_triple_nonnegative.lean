-- Prove2me | Theorems.hex_ad.hex_9a.Thm_Auto_aux_integralFct_triple_nonnegative
-- name    : Auto.aux_integralFct_triple_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:14.160231+00:00
-- url     : https://prove2.me/theorems/ad9ae42d-aa04-5351-baae-b4c06fca2e2a
-- title:
--   Auto: aux integral Fct triple nonnegative
-- statement:
--   The product-square form of the Fubini integral in the positivity part of
--   `integralFct` (Lemma `Auto.integralFct`) is nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1338-L1364
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1338-L1364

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
universe u

theorem Auto.aux_integralFct_triple_nonnegative (A : ℝ × ℝ → ℝ)
    (hH : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹)
      ((volume.restrict (Set.Icc 1 2)).prod volume)) :
    0 ≤ ∫ q : ℝ × (ℝ × ℝ),
      A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹
        ∂((volume.restrict (Set.Icc 1 2)).prod volume) := by sorry
