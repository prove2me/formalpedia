-- Prove2me | Theorems.hex_c1.hex_58.Thm_OpenProblems_QEDM045Aux_long_arc_300_310
-- name    : OpenProblems.QEDM045Aux.long_arc_300_310
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:24.158976+00:00
-- url     : https://prove2.me/theorems/c1582057-ea08-547e-998e-02f623acdc70
-- title:
--   Symmetric ABC long return, rectangles 300 to 310
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 300 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 310, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 31 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_300_310 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(1080249874319189/35184372088832),(-2225944230059161/70368744177664),(4339232097995601/140737488355328)]
    let inA : R3 := ![(-1153791015686043/2417851639229258349412352),(-6340474434697883/9671406556917033397649408),(717008656868163/1208925819614629174706176)]
    let inB : R3 := ![(-3393600210526191/302231454903657293676544),(3151270514716635/151115727451828646838272),(2286758118920949/1208925819614629174706176)]
    let ix : R3 := ![(-540017092735077812781551639000679371382938045977903235072/798989201572346872592096865750495366428576382347),(-339515594736243237370695615061041885169218471053722910720/798989201572346872592096865750495366428576382347),(537370076567734438553408965593955500622989258065872683008/798989201572346872592096865750495366428576382347)]
    let dst : R3 := ![(4681279902331115/140737488355328),(-8351713558109147/281474976710656),(4726049890395555/140737488355328)]
    let b0 : R3 := ![(565971313657227/1208925819614629174706176),(-7672933567998335/77371252455336267181195264),(-7249161051122929/19342813113834066795298816)]
    let b1 : R3 := ![(-2793529202641035/302231454903657293676544),(-6181388383844923/302231454903657293676544),(757884658929569/37778931862957161709568)]
    let mx : R3 := ![(4549128993330637277881566474229331001078847973448988229632/3252245002567876563377242990686714054844896419253),(-1321569706180885289889911683623460062244228001344948011008/1084081667522625521125747663562238018281632139751),(-216232005135237039807468256218621359992034517617291034624/361360555840875173708582554520746006093877379917)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
