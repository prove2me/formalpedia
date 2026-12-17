-- Prove2me | Theorems.hex_be.hex_4c.Thm_OpenProblems_QEDM045Aux_long_arc_530_540
-- name    : OpenProblems.QEDM045Aux.long_arc_530_540
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:24.198049+00:00
-- url     : https://prove2.me/theorems/be4c0ee1-9ba5-5e17-af9e-7ce3b13b04f0
-- title:
--   Symmetric ABC long return, rectangles 530 to 540
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 530 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 540, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 54 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_530_540 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6025796990286213/140737488355328),(-7326244215352241/140737488355328),(911567680087785/17592186044416)]
    let inA : R3 := ![(5950188169267927/604462909807314587353088),(8301263322953501/4835703278458516698824704),(6382798121417023/604462909807314587353088)]
    let inB : R3 := ![(5386661992357511/38685626227668133590597632),(5501138608896067/9671406556917033397649408),(-3344699547980087/4835703278458516698824704)]
    let ix : R3 := ![(1211241767751234545810045353436648446222167592355833577472/20569387144622945555539678837157500023927852565709),(583766276328622621552817974485452824066586953035171233792/20569387144622945555539678837157500023927852565709),(31474307530024031111398812791648767061906524984947245056/894321180200997632849551253789456522779471850683)]
    let dst : R3 := ![(6109444114779893/140737488355328),(-7526610983922523/140737488355328),(3677228949095681/70368744177664)]
    let b0 : R3 := ![(8120559700412503/2417851639229258349412352),(2536423130788537/604462909807314587353088),(5647817921629361/1208925819614629174706176)]
    let b1 : R3 := ![(3707608960221105/1208925819614629174706176),(98570410102331/75557863725914323419136),(495447271082359/302231454903657293676544)]
    let mx : R3 := ![(-5480308138838405844843806825743731267990653329238654976/32296706596697319652373963241949306877439193505),(5862587932971510872457944209950270337146025164236914688/32296706596697319652373963241949306877439193505),(5587272883306289778376599268113055876375184332776538112/32296706596697319652373963241949306877439193505)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
