-- Prove2me | Theorems.hex_d1.hex_ff.Thm_OpenProblems_QEDM045Aux_short_arc_64_72
-- name    : OpenProblems.QEDM045Aux.short_arc_64_72
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:07.76748+00:00
-- url     : https://prove2.me/theorems/d1ff4f47-ab4e-5828-b5b3-53da891d1b5c
-- title:
--   Symmetric ABC short return, rectangles 64 to 72
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 64 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 72. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 9 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_64_72 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(18998197087967/2199023255552),(-2668060247765405/562949953421312),(2645228611633295/281474976710656)]
    let inA : R3 := ![(1493327672179403/302231454903657293676544),(-5554766217996365/2417851639229258349412352),(-1940732334399847/604462909807314587353088)]
    let inB : R3 := ![(-1493327672179403/302231454903657293676544),(-1940732334399847/604462909807314587353088),(-5554766217996365/2417851639229258349412352)]
    let ix : R3 := ![(813421191223222475915411921182426455403045637737116860416/8175549540509401300247234841422918970865211577339),(-666968208084747969947115401983123141086316898504176304128/8175549540509401300247234841422918970865211577339),(-272439183694790882194417119211860120574843854990098825216/2725183180169800433415744947140972990288403859113)]
    let dst : R3 := ![(5013685515987983/562949953421312),(-1521418800683605/281474976710656),(5470216349008605/562949953421312)]
    let b0 : R3 := ![(196115859333277/18889465931478580854784),(1947607743513473/151115727451828646838272),(-7061521359470503/302231454903657293676544)]
    let b1 : R3 := ![(-1106436397171051/1208925819614629174706176),(-13030228594717/18889465931478580854784),(-871702692911677/38685626227668133590597632)]
    let mx : R3 := ![(-2590815252721929620414172016062612423678972566614048768/724864283436502906331104860442217078664007736655),(4408977510568088587123587242917574929719089403315355648/724864283436502906331104860442217078664007736655),(-901310064024019017771000555609823704611604236297306112/21965584346560694131245601831582335717091143535)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((1392242705533241031813/703687441776640000000) : ℝ) (1392243831433147874437/703687441776640000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
