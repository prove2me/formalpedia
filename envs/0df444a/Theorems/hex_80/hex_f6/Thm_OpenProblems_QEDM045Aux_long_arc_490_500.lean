-- Prove2me | Theorems.hex_80.hex_f6.Thm_OpenProblems_QEDM045Aux_long_arc_490_500
-- name    : OpenProblems.QEDM045Aux.long_arc_490_500
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:57:10.593939+00:00
-- url     : https://prove2.me/theorems/80f64076-421a-5681-9d8d-f7cd2ee97649
-- title:
--   Symmetric ABC long return, rectangles 490 to 500
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 490 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 500, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 50 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_490_500 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(761213399485437/17592186044416),(-6295543578397703/140737488355328),(971823425612831/17592186044416)]
    let inA : R3 := ![(-1006682123958465/604462909807314587353088),(6016190959975729/9671406556917033397649408),(-4676760738268573/2417851639229258349412352)]
    let inB : R3 := ![(-6725380438917173/2417851639229258349412352),(1341758016746339/302231454903657293676544),(8806019698262721/604462909807314587353088)]
    let ix : R3 := ![(-314645314722690726168391351912936090237851158729581395968/841556635534035748827333294528276317180279182231),(830950082187101686086014010020499718437775167068148072448/4207783177670178744136666472641381585901395911155),(-553599110797362201481697173278255961012859558457344262144/4207783177670178744136666472641381585901395911155)]
    let dst : R3 := ![(5770133753063625/140737488355328),(-6648963106647897/140737488355328),(7533913827194239/140737488355328)]
    let b0 : R3 := ![(7534992179676093/9671406556917033397649408),(-6084596952580815/9671406556917033397649408),(-1635236100650235/9671406556917033397649408)]
    let b1 : R3 := ![(-2003500468463987/302231454903657293676544),(3258149737034003/302231454903657293676544),(-1738915958041501/302231454903657293676544)]
    let mx : R3 := ![(230671709904971391294544212251190130603914656405883191296/233859265265022111848041649971918048005565251531),(-9733039743101855532102118249860742659074348739272376320/233859265265022111848041649971918048005565251531),(-94668669380233377562224971703604224689782475756304072704/77953088421674037282680549990639349335188417177)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
