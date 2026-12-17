-- Prove2me | Theorems.hex_64.hex_a0.Thm_OpenProblems_QEDM045Aux_long_arc_550_560
-- name    : OpenProblems.QEDM045Aux.long_arc_550_560
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:10:28.694009+00:00
-- url     : https://prove2.me/theorems/64a006b2-2c09-567e-9124-a22085bffa21
-- title:
--   Symmetric ABC long return, rectangles 550 to 560
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 550 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 560, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 56 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_550_560 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6048365917532775/140737488355328),(-3978417392055349/70368744177664),(3892685818294433/70368744177664)]
    let inA : R3 := ![(-8798443082905039/2417851639229258349412352),(5633818665321007/9671406556917033397649408),(8948015196139141/9671406556917033397649408)]
    let inB : R3 := ![(-3820691686852665/1208925819614629174706176),(5835301011614229/1208925819614629174706176),(2923880606975371/604462909807314587353088)]
    let ix : R3 := ![(-717096358972008339009925865361620536751117780323347202048/2271910075644226442466196087244830171926637359601),(-281500523319469256575187640547907317412012268276854816768/2271910075644226442466196087244830171926637359601),(-187621171378061464796653399889922705540466599120542367744/2271910075644226442466196087244830171926637359601)]
    let dst : R3 := ![(3099071667692283/70368744177664),(-989136067344117/17592186044416),(7996940546780057/140737488355328)]
    let b0 : R3 := ![(6442725148145811/9671406556917033397649408),(-5072322363128171/4835703278458516698824704),(3818162393107707/19342813113834066795298816)]
    let b1 : R3 := ![(-149219566760709/18889465931478580854784),(5954785941305715/1208925819614629174706176),(8439923955520761/2417851639229258349412352)]
    let mx : R3 := ![(-66142727178713707096956341851181645087463086873831800832/367389527297792114088288876911270943417910396783),(-332208467147494482186648359506905408157865175562374348800/367389527297792114088288876911270943417910396783),(319093824739289891272468857379339891817377084286043160576/367389527297792114088288876911270943417910396783)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
