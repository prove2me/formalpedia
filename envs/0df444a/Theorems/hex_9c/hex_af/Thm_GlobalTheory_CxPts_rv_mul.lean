-- Prove2me | Theorems.hex_9c.hex_af.Thm_GlobalTheory_CxPts_rv_mul
-- name    : GlobalTheory.CxPts.rv_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:50:43.937131+00:00
-- url     : https://prove2.me/theorems/9caf5a9f-910c-5b14-8217-4e05e4ccd282
-- title:
--   Cx Pts: rv mul
-- statement:
--   The Cx Pts construction uses the rv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L183-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L183-L194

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
variable {D : ℕ} {U' U'' : Y.Opens} {η : FormsOn p D U} {η' : FormsOn p D U'}
  {η'' : FormsOn p D U''}

theorem GlobalTheory.CxPts.rv_mul (hη : IsFrame η) (hη' : IsFrame η') (hη'' : IsFrame η'') (h : y ∈ ptsIn p σ U)
    (h' : y ∈ ptsIn p σ U') (h'' : y ∈ ptsIn p σ U'') :
    rv σ hη hη' y * rv σ hη' hη'' y = rv σ hη hη'' y := by sorry
