-- Prove2me | Theorems.hex_b3.hex_8d.Thm_GlobalTheory_CxPts_mem_pow_iff
-- name    : GlobalTheory.CxPts.mem_pow_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:42:56.864256+00:00
-- url     : https://prove2.me/theorems/b38d619f-c79b-50e3-9afe-9ae2763c59c0
-- title:
--   Cx Pts: mem pow iff
-- statement:
--   The Cx Pts construction uses the mem pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L153-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L153-L161

import Mathlib
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.CxPts
variable {A B : LB Y} {y : CxPts p σ} {U W : Y.Opens}

theorem GlobalTheory.CxPts.mem_pow_iff {n : ℤ} {j : PUnit → B.ι} :
    y ∈ ptsIn p σ ((LB.LinComb B (fun _ => 𝟙 Y) fun _ => n).U j) ↔
      y ∈ ptsIn p σ (B.U (j PUnit.unit)) := by sorry
