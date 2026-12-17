-- Prove2me | Theorems.hex_bd.hex_5e.Thm_OpenProblems_QEDM045Aux_long_arc_540_550
-- name    : OpenProblems.QEDM045Aux.long_arc_540_550
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:53.106766+00:00
-- url     : https://prove2.me/theorems/bd5e4786-3ced-5a7a-84ae-f7b056a15d1b
-- title:
--   Symmetric ABC long return, rectangles 540 to 550
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 540 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 550, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 55 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_540_550 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6109444114779893/140737488355328),(-7526610983922523/140737488355328),(3677228949095681/70368744177664)]
    let inA : R3 := ![(8120559700412503/2417851639229258349412352),(2536423130788537/604462909807314587353088),(5647817921629361/1208925819614629174706176)]
    let inB : R3 := ![(3707608960221105/1208925819614629174706176),(98570410102331/75557863725914323419136),(495447271082359/302231454903657293676544)]
    let ix : R3 := ![(-5480308138838405844843806825743731267990653329238654976/32296706596697319652373963241949306877439193505),(5862587932971510872457944209950270337146025164236914688/32296706596697319652373963241949306877439193505),(5587272883306289778376599268113055876375184332776538112/32296706596697319652373963241949306877439193505)]
    let dst : R3 := ![(6048365917532775/140737488355328),(-3978417392055349/70368744177664),(3892685818294433/70368744177664)]
    let b0 : R3 := ![(-8798443082905039/2417851639229258349412352),(5633818665321007/9671406556917033397649408),(8948015196139141/9671406556917033397649408)]
    let b1 : R3 := ![(-3820691686852665/1208925819614629174706176),(5835301011614229/1208925819614629174706176),(2923880606975371/604462909807314587353088)]
    let mx : R3 := ![(-717096358972008339009925865361620536751117780323347202048/2271910075644226442466196087244830171926637359601),(-281500523319469256575187640547907317412012268276854816768/2271910075644226442466196087244830171926637359601),(-187621171378061464796653399889922705540466599120542367744/2271910075644226442466196087244830171926637359601)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
