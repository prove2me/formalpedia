-- Prove2me | Theorems.hex_93.hex_ea.Thm_Annulus_pruning_hole
-- name    : Annulus.pruning_hole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:42.11494+00:00
-- url     : https://prove2.me/theorems/93eae82d-88d0-5456-8d7f-cf31371fc81f
-- title:
--   Annulus: pruning hole
-- statement:
--   Theorem 4.3: every final pruning amplifies the hole by the factor `ρ/(1000 r)`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L107-L298
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean#L107-L298

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 4000000

theorem Annulus.pruning_hole (P : ι → Plank) {w r : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hr : 0 < r) (hrρ : r ≤ kRho / 2000) (hwr : w ≤ r / 100) (hsep : AngleSep P w)
    (hH : holeF P ⊆ closedBall 0 r) {pairs : Finset (ι × ι)}
    (hfin : IsFinalPruning P pairs) :
    ENNReal.ofReal (kRho / (1000 * r)) * volume (holeF P) ≤ volume (finalHole P pairs) := by sorry
