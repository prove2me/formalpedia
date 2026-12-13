-- Prove2me | Theorems.hex_98.hex_28.Thm_RefractedLevy2010_Bridges_shiftedRootStrictOrder
-- name    : RefractedLevy2010.Bridges.shiftedRootStrictOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:01:15.199664+00:00
-- url     : https://prove2.me/theorems/9828a75d-7d5f-5a6f-b03b-563df4af832b
-- title:
--   Strict ordering of the positive roots under a downward drift shift
-- statement:
--   At positive discount, subtracting a strictly positive multiple of the argument strictly increases the greatest nonnegative inverse root, provided the shifted exponent is continuous and tends to infinity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.shiftedRootStrictOrder (ψ : ℝ → ℝ) (δ q p r : ℝ) (hδ : 0 < δ) (hq : 0 < q)
    (hzero : ψ 0 = 0)
    (hcont : ContinuousOn (fun θ => ψ θ - δ*θ) (Ici (0 : ℝ)))
    (htop : Tendsto (fun θ => ψ θ - δ*θ) atTop atTop)
    (hp : IsRoot ψ q p) (hr : IsRoot (fun θ => ψ θ - δ*θ) q r) :
    0 < p ∧ p < r  := by sorry
