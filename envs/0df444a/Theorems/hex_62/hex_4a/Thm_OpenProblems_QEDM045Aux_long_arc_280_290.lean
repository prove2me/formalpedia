-- Prove2me | Theorems.hex_62.hex_4a.Thm_OpenProblems_QEDM045Aux_long_arc_280_290
-- name    : OpenProblems.QEDM045Aux.long_arc_280_290
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:50.621283+00:00
-- url     : https://prove2.me/theorems/624a75be-c804-5a82-a21f-2743acf29560
-- title:
--   Symmetric ABC long return, rectangles 280 to 290
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 280 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 290, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 29 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_280_290 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(271044487653325/8796093022208),(-7799846160528005/281474976710656),(1868683079641865/70368744177664)]
    let inA : R3 := ![(8301567247799203/4835703278458516698824704),(5215880738547955/1208925819614629174706176),(6500266864973881/1208925819614629174706176)]
    let inB : R3 := ![(2679091974823577/604462909807314587353088),(3313018163882891/2417851639229258349412352),(-8494007367246739/38685626227668133590597632)]
    let ix : R3 := ![(-324210374618379688750591900758584593497191322660192124928/17187534765931122355675116696130398173034402604215),(1397776167715944015838847410674532644760163351784501280768/17187534765931122355675116696130398173034402604215),(2178477378706252512589289825123813084052197961188471996416/17187534765931122355675116696130398173034402604215)]
    let dst : R3 := ![(2145017954751321/70368744177664),(-4286092256082443/140737488355328),(4113385437084251/140737488355328)]
    let b0 : R3 := ![(-8731819821525889/4835703278458516698824704),(7428374260094599/4835703278458516698824704),(2880417237232723/2417851639229258349412352)]
    let b1 : R3 := ![(-1520575586974239/604462909807314587353088),(6448252808236005/1208925819614629174706176),(5779469216048435/1208925819614629174706176)]
    let mx : R3 := ![(-2992051690845166203928649066612724736025224372596894597120/3422188677592817549623791440864999988589456082333),(-506961923823456120113756952966211854965650192147563937792/3422188677592817549623791440864999988589456082333),(-1008788635291195660711761717108618174138889823845393367040/3422188677592817549623791440864999988589456082333)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
