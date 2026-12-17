-- Prove2me | Theorems.hex_9c.hex_2d.Thm_OpenProblems_QEDM045Aux_long_arc_880_890
-- name    : OpenProblems.QEDM045Aux.long_arc_880_890
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:56.982936+00:00
-- url     : https://prove2.me/theorems/9c2da059-f5c3-597c-a230-5639e1081263
-- title:
--   Symmetric ABC long return, rectangles 880 to 890
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 880 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 890, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 89 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_880_890 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2655156796075415/35184372088832),(-1541307670201621/17592186044416),(388213918499829/4398046511104)]
    let inA : R3 := ![(4302218186922411/9671406556917033397649408),(-7177823562691577/4835703278458516698824704),(6934602521361255/9671406556917033397649408)]
    let inB : R3 := ![(-2463673129832427/604462909807314587353088),(1472715704796485/604462909807314587353088),(4623857741654179/2417851639229258349412352)]
    let ix : R3 := ![(-88584132726112391999029487858251348387869369134479310848/1086989396481778807204307134473570052607774437595),(-526210755905392261003684321070449850582127169528599150592/1086989396481778807204307134473570052607774437595),(481603481623293940626937424940660638630485526494759092224/1086989396481778807204307134473570052607774437595)]
    let dst : R3 := ![(2730875369766009/35184372088832),(-6058830120137077/70368744177664),(6376190070917793/70368744177664)]
    let b0 : R3 := ![(131610252136787/37778931862957161709568),(-7003714126848793/19342813113834066795298816),(-4635658402575407/2417851639229258349412352)]
    let b1 : R3 := ![(-1865397708719099/302231454903657293676544),(-1391956543485823/151115727451828646838272),(2696427038349947/2417851639229258349412352)]
    let mx : R3 := ![(3269496690273756704851593277666890098944142655453178888192/16678553441130489474989046001336164297116904251117),(-2468299330351839123004452203040893579273572576505708412928/16678553441130489474989046001336164297116904251117),(-2292275407833882659088758124061622427355425878104048926720/16678553441130489474989046001336164297116904251117)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
