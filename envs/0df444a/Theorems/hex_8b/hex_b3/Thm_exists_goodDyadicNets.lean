-- Prove2me | Theorems.hex_8b.hex_b3.Thm_exists_goodDyadicNets
-- name    : exists_goodDyadicNets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:44.056033+00:00
-- url     : https://prove2.me/theorems/8bb3d2b4-de08-533d-abbb-79974f37b2ca
-- title:
--   exists good Dyadic Nets: exists good Dyadic Nets
-- statement:
--   Good dyadic nets exist for nonempty totally bounded sets.
--       The key insight: use exists_enet_subset_from_half at each scale, which gives an eps-net
--       inside s with cardinality ≤ coveringNumber(eps/2). Since dyadicScale D k / 2 = dyadicScale D (k+1),
--       this gives the desired cardinality bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L82-L106
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L82-L106

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem exists_goodDyadicNets {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {D : ℝ} (hD : 0 < D) :
    Nonempty (GoodDyadicNets s D hD hs) := by sorry
