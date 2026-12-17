-- Prove2me | Theorems.hex_c3.hex_32.Thm_OpenProblems_QEDM045Aux_long_arc_240_250
-- name    : OpenProblems.QEDM045Aux.long_arc_240_250
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:57:11.649628+00:00
-- url     : https://prove2.me/theorems/c33297df-88a2-5354-93ed-d47e51a399a5
-- title:
--   Symmetric ABC long return, rectangles 240 to 250
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 240 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 250, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 25 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_240_250 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(3546346881463671/140737488355328),(-6975396923581913/281474976710656),(3580002075005451/140737488355328)]
    let inA : R3 := ![(4526440785794775/38685626227668133590597632),(-7558621050529131/19342813113834066795298816),(3652913022700901/19342813113834066795298816)]
    let inB : R3 := ![(-4679572170756389/302231454903657293676544),(2798543753724227/302231454903657293676544),(8778838168086665/1208925819614629174706176)]
    let ix : R3 := ![(-252847720199022175942062467146926544491632322048042205184/815385733117338527100451096170060639975610902391),(-1499068902781984026800744571575083735187904251855349219328/815385733117338527100451096170060639975610902391),(1372386961340543141639111013244256884590204455656450162688/815385733117338527100451096170060639975610902391)]
    let dst : R3 := ![(7698511592881025/281474976710656),(-409357527841467/17592186044416),(7819144691690241/281474976710656)]
    let b0 : R3 := ![(8867747179256613/9671406556917033397649408),(-7368765494152005/77371252455336267181195264),(-4880716386296277/9671406556917033397649408)]
    let b1 : R3 := ![(-7086103215993039/302231454903657293676544),(-1322099600137037/37778931862957161709568),(2565791879607235/604462909807314587353088)]
    let mx : R3 := ![(4140485149339302939523322170863883444330652844878167277568/5558954778173682590646596786444678525588660573825),(-9378160361896667876120140285363784397097571846342737657856/16676864334521047771939790359334035576765981721475),(-791616754205819127323018962550566725443134973680711368704/1516078575865549797449071850848548688796907429225)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
