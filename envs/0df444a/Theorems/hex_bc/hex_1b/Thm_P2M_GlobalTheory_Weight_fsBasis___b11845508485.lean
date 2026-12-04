-- Prove2me | Theorems.hex_bc.hex_1b.Thm_P2M_GlobalTheory_Weight_fsBasis___b11845508485
-- name    : P2M_GlobalTheory_Weight_fsBasis___b11845508485
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:42:54.007478+00:00
-- url     : https://prove2.me/theorems/bc1bec57-a539-52ab-885f-38d50f2bdbba
-- title:
--   P2 M Global Theory Weight fs Basis   b11845508485: P2 M Global Theory Weight fs Basis   b11845508485
-- statement:
--   The P2 M Global Theory Weight fs Basis   b11845508485 construction uses the P2 M Global Theory Weight fs Basis   b11845508485 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L601-L605
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L601-L605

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
open CxPts
open GlobalTheory.Weight
variable {A B : LB Y} (φ : Weight p σ B) {y : CxPts p σ} {s : B.ι → CxPts p σ → ℂ}
variable {α : Type*} [Fintype α] {e : α → B.ι → CxPts p σ → ℂ}
variable [DecidableEq α]

theorem P2M_GlobalTheory_Weight_fsBasis___b11845508485 (hB : B.IsLB) (b : α → B.Sec) (hb : ⨆ j, nonzeroLocus (b j) = ⊤)
    (M : Matrix α α ℂ) (hM : M.det ≠ 0) (i : B.ι) (y : CxPts p σ) :
    (fsBasis p σ hB b hb M hM).φ i y =
      Real.log (∑ a, ‖∑ j, M j a * valR y.1 (B.U i) ((b j).f i)‖ ^ 2) := by sorry

alias «GlobalTheory».«Weight».«fsBasis_φ» := P2M_GlobalTheory_Weight_fsBasis___b11845508485
