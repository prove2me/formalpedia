-- Prove2me | Theorems.hex_80.hex_94.Thm_OpenProblems_QEDM045Aux_long_arc_650_660
-- name    : OpenProblems.QEDM045Aux.long_arc_650_660
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:53.339485+00:00
-- url     : https://prove2.me/theorems/809462a7-d6ca-53c2-b185-ddbbf8c6429d
-- title:
--   Symmetric ABC long return, rectangles 650 to 660
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 650 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 660, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 66 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_650_660 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(7477566233967767/140737488355328),(-4379607912204329/70368744177664),(1163676116968705/17592186044416)]
    let inA : R3 := ![(2793529202641035/302231454903657293676544),(757884658929569/37778931862957161709568),(-6181388383844923/302231454903657293676544)]
    let inB : R3 := ![(-565971313657227/1208925819614629174706176),(-7249161051122929/19342813113834066795298816),(-7672933567998335/77371252455336267181195264)]
    let ix : R3 := ![(-16110938347241391865886466820374541118648281077479636992/3252245002567876326376006862901217140883615235505),(5657201567424835346675995814879811109797821164336185344/361360555840875147375111873655690793431512803945),(-38785065680575062920567436070714414679111531691499323392/1084081667522625442125335620967072380294538411835)]
    let dst : R3 := ![(3918923319511063/70368744177664),(-2286508404202153/35184372088832),(2258344313671473/35184372088832)]
    let b0 : R3 := ![(3393600210526191/302231454903657293676544),(2286758118920949/1208925819614629174706176),(3151270514716635/151115727451828646838272)]
    let b1 : R3 := ![(1153791015686043/2417851639229258349412352),(717008656868163/1208925819614629174706176),(-6340474434697883/9671406556917033397649408)]
    let mx : R3 := ![(3253030831249416000134251573550001825255749152361414656/114141314510335283521602737168402409195212094711),(9522542562388239044680821604452565581536410207483068416/798989201572346984651219160178816864366484662977),(8396577794381893087507162558284449352520986626476736512/266329733857448994883739720059605621455494887659)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
