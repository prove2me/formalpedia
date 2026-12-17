-- Prove2me | Theorems.hex_a8.hex_66.Thm_OpenProblems_QEDM045Aux_long_arc_750_760
-- name    : OpenProblems.QEDM045Aux.long_arc_750_760
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:39.610754+00:00
-- url     : https://prove2.me/theorems/a866764d-aa10-5e9a-9db1-f6f93856d5c8
-- title:
--   Symmetric ABC long return, rectangles 750 to 760
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 750 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 760, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 76 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_750_760 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2195688343847253/35184372088832),(-5308451100989519/70368744177664),(5288682429011591/70368744177664)]
    let inA : R3 := ![(-2538191951294329/9671406556917033397649408),(-1732941153437233/1208925819614629174706176),(5541737591741769/4835703278458516698824704)]
    let inB : R3 := ![(-6038370279916253/1208925819614629174706176),(3237940632263521/604462909807314587353088),(4506608634723731/4835703278458516698824704)]
    let ix : R3 := ![(-680558038161576344027718912437845810334850034590143217664/2658109150889652681422055592243936005447384807767),(-75482609256151117443735727623687688339383856300994592768/241646286444513880129277781113085091404307709797),(1125031470197321564577638531982672233795669669343307759616/2658109150889652681422055592243936005447384807767)]
    let dst : R3 := ![(2284218724441723/35184372088832),(-2587286453947405/35184372088832),(1369500590783149/17592186044416)]
    let b0 : R3 := ![(4539316005990595/2417851639229258349412352),(-3491937419706701/77371252455336267181195264),(-6843211639857405/4835703278458516698824704)]
    let b1 : R3 := ![(-765276562022527/151115727451828646838272),(-6888328386397521/604462909807314587353088),(949707147196793/151115727451828646838272)]
    let mx : R3 := ![(1053696169535059799693536477668436104394703455724450611200/2900047534453974225798968817528688265174014967773),(-813187430838204181484376082835897929636809500991571361792/2900047534453974225798968817528688265174014967773),(-625462844563530650321676329559435161639296475428087136256/2900047534453974225798968817528688265174014967773)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
