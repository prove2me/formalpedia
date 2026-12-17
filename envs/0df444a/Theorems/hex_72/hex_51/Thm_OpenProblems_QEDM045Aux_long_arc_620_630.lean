-- Prove2me | Theorems.hex_72.hex_51.Thm_OpenProblems_QEDM045Aux_long_arc_620_630
-- name    : OpenProblems.QEDM045Aux.long_arc_620_630
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:21.787369+00:00
-- url     : https://prove2.me/theorems/72517afc-22e4-5d99-9b74-7c7806264f60
-- title:
--   Symmetric ABC long return, rectangles 620 to 630
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 620 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 630, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 63 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_620_630 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6972446646498873/140737488355328),(-554644923576941/8796093022208),(4379290076659807/70368744177664)]
    let inA : R3 := ![(-5132869884529891/4835703278458516698824704),(-7655653727550643/4835703278458516698824704),(3195786085276625/2417851639229258349412352)]
    let inB : R3 := ![(-5989494053897307/1208925819614629174706176),(5779452406917197/604462909807314587353088),(2144320619283221/2417851639229258349412352)]
    let ix : R3 := ![(-1497185901691576673492476122574775312752733235373131431936/4950059134866365799008974356588880788117321239425),(-910497514427887894309314955361854867950109745712430317568/4950059134866365799008974356588880788117321239425),(290435680698650925062277814018270821849914064342830022656/990011826973273159801794871317776157623464247885)]
    let dst : R3 := ![(916722533063075/17592186044416),(-8597283165526583/140737488355328),(2286671457074081/35184372088832)]
    let b0 : R3 := ![(1283581848378671/1208925819614629174706176),(-1634151781939867/9671406556917033397649408),(-8532335587477863/9671406556917033397649408)]
    let b1 : R3 := ![(-2506519427637915/604462909807314587353088),(-5530416752903887/604462909807314587353088),(2732216713127971/302231454903657293676544)]
    let mx : R3 := ![(1021571028182776287474220687382561805553762627572635533312/1617500218630986676377398700323831127445456956697),(-891134792949821565797578765224557626991941753119931629568/1617500218630986676377398700323831127445456956697),(-433303688502501388340244983618373613511844539345464721408/1617500218630986676377398700323831127445456956697)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
