-- Prove2me | Theorems.hex_93.hex_00.Thm_OpenProblems_QEDM045Aux_long_arc_160_170
-- name    : OpenProblems.QEDM045Aux.long_arc_160_170
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:29.160056+00:00
-- url     : https://prove2.me/theorems/93005234-3483-525e-a3c5-81969c9c15a9
-- title:
--   Symmetric ABC long return, rectangles 160 to 170
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 160 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 170, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 17 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_160_170 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5084611272962471/281474976710656),(-4816471366820621/281474976710656),(4468437221294297/281474976710656)]
    let inA : R3 := ![(-70342493527939/151115727451828646838272),(3317440594081291/2417851639229258349412352),(1548121358562225/1208925819614629174706176)]
    let inB : R3 := ![(4277230013162991/2417851639229258349412352),(2940573053721357/604462909807314587353088),(1575369659898627/302231454903657293676544)]
    let ix : R3 := ![(-123879667703017717135208074591750279816278497658318880768/117578222301402609140651809196354581004740082625),(34340307531638214376962224755176044603780638719604686848/117578222301402609140651809196354581004740082625),(9992980059672944540253469901716947180590678484277264384/117578222301402609140651809196354581004740082625)]
    let dst : R3 := ![(316221462389035/17592186044416),(-2686404504648157/140737488355328),(1269428068696489/70368744177664)]
    let b0 : R3 := ![(-140367343807575/151115727451828646838272),(-5168486745043939/9671406556917033397649408),(281056772496555/604462909807314587353088)]
    let b1 : R3 := ![(-7986760814293207/1208925819614629174706176),(8076116281352411/302231454903657293676544),(2766615251346139/302231454903657293676544)]
    let mx : R3 := ![(-2525653773163707793481535035434995256061602538950471188480/3545094011581305016538562356069019546612895580951),(-1081886236404336327164765336887612473042418065912377638912/3545094011581305016538562356069019546612895580951),(1335382973871994534028298530121499121796696845757792124928/3545094011581305016538562356069019546612895580951)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
