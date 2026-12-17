-- Prove2me | Theorems.hex_79.hex_44.Thm_OpenProblems_QEDM045Aux_long_arc_870_880
-- name    : OpenProblems.QEDM045Aux.long_arc_870_880
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:10:29.651635+00:00
-- url     : https://prove2.me/theorems/79446ccc-e227-5e84-879b-68d6d97b0f2e
-- title:
--   Symmetric ABC long return, rectangles 870 to 880
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 870 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 880, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 88 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_870_880 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5234042662251163/70368744177664),(-3093069026446583/35184372088832),(6102106029362129/70368744177664)]
    let inA : R3 := ![(-279584477290103/37778931862957161709568),(2551627704956761/1208925819614629174706176),(781460780698367/302231454903657293676544)]
    let inB : R3 := ![(-4239805067416653/2417851639229258349412352),(6124779778498635/2417851639229258349412352),(6014616636627587/2417851639229258349412352)]
    let ix : R3 := ![(-745920154440684944021859039929699330042689945793978171392/4319526161044876095957660234227961789420791623309),(-304157005722786568255304971959613341500340425357738901504/4319526161044876095957660234227961789420791623309),(-216083825630977467212542962576382425348236615422499094528/4319526161044876095957660234227961789420791623309)]
    let dst : R3 := ![(2655156796075415/35184372088832),(-1541307670201621/17592186044416),(388213918499829/4398046511104)]
    let b0 : R3 := ![(4302218186922411/9671406556917033397649408),(-7177823562691577/4835703278458516698824704),(6934602521361255/9671406556917033397649408)]
    let b1 : R3 := ![(-2463673129832427/604462909807314587353088),(1472715704796485/604462909807314587353088),(4623857741654179/2417851639229258349412352)]
    let mx : R3 := ![(-88584132726112391999029487858251348387869369134479310848/1086989396481778807204307134473570052607774437595),(-526210755905392261003684321070449850582127169528599150592/1086989396481778807204307134473570052607774437595),(481603481623293940626937424940660638630485526494759092224/1086989396481778807204307134473570052607774437595)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
