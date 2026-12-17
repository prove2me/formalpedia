-- Prove2me | Theorems.hex_b4.hex_ca.Thm_OpenProblems_QEDM045Aux_long_arc_740_750
-- name    : OpenProblems.QEDM045Aux.long_arc_740_750
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:33.982795+00:00
-- url     : https://prove2.me/theorems/b4cafd68-b89c-5706-af2c-e7aec2ab4426
-- title:
--   Symmetric ABC long return, rectangles 740 to 750
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 740 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 750, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 75 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_740_750 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(543763595408989/8796093022208),(-5277553784306017/70368744177664),(324521643055931/4398046511104)]
    let inA : R3 := ![(-7627928289185403/1208925819614629174706176),(7983793420176871/2417851639229258349412352),(1606392551551705/604462909807314587353088)]
    let inB : R3 := ![(-294588295697071/151115727451828646838272),(5945112207067145/2417851639229258349412352),(2674743260321069/1208925819614629174706176)]
    let ix : R3 := ![(-86867736539730116826440087892113499663131461460003127296/333103124479502701215606857181477886704403184623),(-33273193857769295148976414840938059494299982489075056640/333103124479502701215606857181477886704403184623),(-39560923005275848175854610716001707559721633123624026112/333103124479502701215606857181477886704403184623)]
    let dst : R3 := ![(2195688343847253/35184372088832),(-5308451100989519/70368744177664),(5288682429011591/70368744177664)]
    let b0 : R3 := ![(-2538191951294329/9671406556917033397649408),(-1732941153437233/1208925819614629174706176),(5541737591741769/4835703278458516698824704)]
    let b1 : R3 := ![(-6038370279916253/1208925819614629174706176),(3237940632263521/604462909807314587353088),(4506608634723731/4835703278458516698824704)]
    let mx : R3 := ![(-680558038161576344027718912437845810334850034590143217664/2658109150889652681422055592243936005447384807767),(-75482609256151117443735727623687688339383856300994592768/241646286444513880129277781113085091404307709797),(1125031470197321564577638531982672233795669669343307759616/2658109150889652681422055592243936005447384807767)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
