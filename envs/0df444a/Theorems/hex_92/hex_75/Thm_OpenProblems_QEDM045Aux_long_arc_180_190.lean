-- Prove2me | Theorems.hex_92.hex_75.Thm_OpenProblems_QEDM045Aux_long_arc_180_190
-- name    : OpenProblems.QEDM045Aux.long_arc_180_190
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:30.32357+00:00
-- url     : https://prove2.me/theorems/92754214-2ddb-5afe-a69f-aa5ea8d7dd80
-- title:
--   Symmetric ABC long return, rectangles 180 to 190
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 180 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 190, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 19 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_180_190 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5703760609455875/281474976710656),(-4899935571463023/281474976710656),(5787859678321585/281474976710656)]
    let inA : R3 := ![(5712796693675971/19342813113834066795298816),(-6860463445827901/38685626227668133590597632),(-6082202251596613/38685626227668133590597632)]
    let inB : R3 := ![(-7318275766322365/604462909807314587353088),(-7186137441421513/604462909807314587353088),(6216572891728327/302231454903657293676544)]
    let ix : R3 := ![(901979421459281208947985259451498968700171688018377179136/470533709402392924723485452952711857470922511631),(-1072331349465677590041887103277736451461831015667314196480/470533709402392924723485452952711857470922511631),(-88874234844790066922777832939554689563598653755909734400/470533709402392924723485452952711857470922511631)]
    let dst : R3 := ![(2980425273632037/140737488355328),(-4832552969141311/281474976710656),(3070216328914245/140737488355328)]
    let b0 : R3 := ![(1033675361302419/604462909807314587353088),(-7044302961152597/9671406556917033397649408),(-18381909553537/18889465931478580854784)]
    let b1 : R3 := ![(-8897819042486193/604462909807314587353088),(-13418300513175/1180591620717411303424),(-3870437850635315/604462909807314587353088)]
    let mx : R3 := ![(2666041307884631619581099791805820931923385251848561623040/8396535555117591550325827011485014017975684549477),(-709696259110451378506257179579725331866386346664100102144/2798845185039197183441942337161671339325228183159),(-783266382701900370076665734933429953621114437219003662336/2798845185039197183441942337161671339325228183159)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
