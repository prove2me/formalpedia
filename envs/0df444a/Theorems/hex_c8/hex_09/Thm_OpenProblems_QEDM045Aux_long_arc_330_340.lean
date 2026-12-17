-- Prove2me | Theorems.hex_c8.hex_09.Thm_OpenProblems_QEDM045Aux_long_arc_330_340
-- name    : OpenProblems.QEDM045Aux.long_arc_330_340
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:49.489183+00:00
-- url     : https://prove2.me/theorems/c8098895-0f93-5e6b-9636-1ec9aa76454c
-- title:
--   Symmetric ABC long return, rectangles 330 to 340
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 330 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 340, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 34 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_330_340 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2412532935897141/70368744177664),(-4338579886507889/140737488355328),(2443991274638815/70368744177664)]
    let inA : R3 := ![(2506519427637915/604462909807314587353088),(2732216713127971/302231454903657293676544),(-5530416752903887/604462909807314587353088)]
    let inB : R3 := ![(-1283581848378671/1208925819614629174706176),(-8532335587477863/9671406556917033397649408),(-1634151781939867/9671406556917033397649408)]
    let ix : R3 := ![(-1988842525713520467700978557002911675147326148004806656/134791684885915568464485768324706962768542153009),(4530486588467886780037158205890277190224280455743537152/134791684885915568464485768324706962768542153009),(-11157405833756838573180302589364302434540162366155259904/134791684885915568464485768324706962768542153009)]
    let dst : R3 := ![(5186399489800009/140737488355328),(-4726685561484599/140737488355328),(1152736734393289/35184372088832)]
    let b0 : R3 := ![(5989494053897307/1208925819614629174706176),(2144320619283221/2417851639229258349412352),(5779452406917197/604462909807314587353088)]
    let b1 : R3 := ![(5132869884529891/4835703278458516698824704),(3195786085276625/2417851639229258349412352),(-7655653727550643/4835703278458516698824704)]
    let mx : R3 := ![(643401967577943201521222675148707222597403851269724962816/9900118269732731755614523888743009044262301489455),(58355330571401063764826542086935876328217376641135935488/1980023653946546351122904777748601808852460297891),(674979603485720824123413874255630175476057729496244027392/9900118269732731755614523888743009044262301489455)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
