-- Prove2me | Theorems.hex_96.hex_ee.Thm_OpenProblems_QEDM045Aux_long_arc_310_320
-- name    : OpenProblems.QEDM045Aux.long_arc_310_320
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:28.113725+00:00
-- url     : https://prove2.me/theorems/96eec990-a8b3-50b6-b7a9-33299c3fcf03
-- title:
--   Symmetric ABC long return, rectangles 310 to 320
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 310 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 320, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 32 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_310_320 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(4681279902331115/140737488355328),(-8351713558109147/281474976710656),(4726049890395555/140737488355328)]
    let inA : R3 := ![(565971313657227/1208925819614629174706176),(-7672933567998335/77371252455336267181195264),(-7249161051122929/19342813113834066795298816)]
    let inB : R3 := ![(-2793529202641035/302231454903657293676544),(-6181388383844923/302231454903657293676544),(757884658929569/37778931862957161709568)]
    let ix : R3 := ![(4549128993330637277881566474229331001078847973448988229632/3252245002567876563377242990686714054844896419253),(-1321569706180885289889911683623460062244228001344948011008/1084081667522625521125747663562238018281632139751),(-216232005135237039807468256218621359992034517617291034624/361360555840875173708582554520746006093877379917)]
    let dst : R3 := ![(2376460201478953/70368744177664),(-4204014645685793/140737488355328),(4859688267120497/140737488355328)]
    let b0 : R3 := ![(1987117414746567/604462909807314587353088),(-1853295904995687/1208925819614629174706176),(-5148254700303191/2417851639229258349412352)]
    let b1 : R3 := ![(-8991257350962765/1208925819614629174706176),(-5833270741736565/1208925819614629174706176),(-8345658859160115/2417851639229258349412352)]
    let mx : R3 := ![(323494391496251577722296542184539286989362906626260992/2163143378568614548709128098873756216177816177),(-5593526665806086681898242323725298985699653907478740992/45426010949940905522891690076348880539734139717),(-757612573691657432469070797932836640983940958099865600/5047334549993433946987965564038764504414904413)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
