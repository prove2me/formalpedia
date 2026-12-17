-- Prove2me | Theorems.hex_a0.hex_13.Thm_OpenProblems_QEDM045Aux_long_arc_780_790
-- name    : OpenProblems.QEDM045Aux.long_arc_780_790
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:18.424584+00:00
-- url     : https://prove2.me/theorems/a0131154-0ce2-5934-b058-7dbead3056a9
-- title:
--   Symmetric ABC long return, rectangles 780 to 790
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 780 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 790, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 79 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_780_790 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(18177667639787/274877906944),(-2647833968910855/35184372088832),(5517648964536351/70368744177664)]
    let inA : R3 := ![(7318275766322365/604462909807314587353088),(6216572891728327/302231454903657293676544),(-7186137441421513/604462909807314587353088)]
    let inB : R3 := ![(-5712796693675971/19342813113834066795298816),(-6082202251596613/38685626227668133590597632),(-6860463445827901/38685626227668133590597632)]
    let ix : R3 := ![(16385677757226183047704609892940573491791944779957272576/3764269675219143049034225408139968128570119993455),(104197777513874382734602658036045302221076126514804686848/3764269675219143049034225408139968128570119993455),(-119666558231682395693209887216799413086288224614944342016/3764269675219143049034225408139968128570119993455)]
    let dst : R3 := ![(4814537218593301/70368744177664),(-2736602394352809/35184372088832),(1349857651269507/17592186044416)]
    let b0 : R3 := ![(7986760814293207/1208925819614629174706176),(2766615251346139/302231454903657293676544),(8076116281352411/302231454903657293676544)]
    let b1 : R3 := ![(140367343807575/151115727451828646838272),(281056772496555/604462909807314587353088),(-5168486745043939/9671406556917033397649408)]
    let mx : R3 := ![(39500109311841266175304436791876056260908782818311536640/3545094011581304714535875948159564845920998893033),(4066699601177122500222109748570734483607048063148883968/322281273780118610412352358923596804174636263003),(107577514338375131949381493434966193244198821223894876160/3545094011581304714535875948159564845920998893033)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
