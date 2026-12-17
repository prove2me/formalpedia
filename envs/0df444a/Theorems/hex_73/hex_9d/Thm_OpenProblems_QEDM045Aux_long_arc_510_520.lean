-- Prove2me | Theorems.hex_73.hex_9d.Thm_OpenProblems_QEDM045Aux_long_arc_510_520
-- name    : OpenProblems.QEDM045Aux.long_arc_510_520
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:34.476473+00:00
-- url     : https://prove2.me/theorems/739d0344-9742-510a-8baa-42d74192bac3
-- title:
--   Symmetric ABC long return, rectangles 510 to 520
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 510 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 520, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 52 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_510_520 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5644766133167231/140737488355328),(-853306927268667/17592186044416),(3747331147212089/70368744177664)]
    let inA : R3 := ![(4095557061503355/1208925819614629174706176),(-7092031181877905/4835703278458516698824704),(-888114368498305/604462909807314587353088)]
    let inB : R3 := ![(-2453015252228873/302231454903657293676544),(-2175980861535335/604462909807314587353088),(-1818795988044781/302231454903657293676544)]
    let ix : R3 := ![(81318261506075353298733142481841742892655679165643620352/473485574051945956848233239271959810037814747175),(-188149836203987075803461005585643678725028655319757094912/1420456722155837870544699717815879430113444241525),(-216472649227814778915840410507779896138845477960299839488/1420456722155837870544699717815879430113444241525)]
    let dst : R3 := ![(1418326207803475/35184372088832),(-6946485051147861/140737488355328),(7558202294605991/140737488355328)]
    let b0 : R3 := ![(6871784804005861/604462909807314587353088),(7221001986787067/604462909807314587353088),(-433451971311031/18889465931478580854784)]
    let b1 : R3 := ![(-4800178906850529/4835703278458516698824704),(-6790936089137283/9671406556917033397649408),(-1847358640524503/38685626227668133590597632)]
    let mx : R3 := ![(-975338941692631582925800356817905766885511298876964864/507862252011670108910410826967622493479218691773),(2817131386191494264397694634028493763184182073397084160/507862252011670108910410826967622493479218691773),(-7049601273358398829771134771859063340483287443107217408/169287417337223369636803608989207497826406230591)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
