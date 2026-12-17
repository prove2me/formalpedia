-- Prove2me | Theorems.hex_93.hex_b9.Thm_OpenProblems_QEDM045Aux_long_arc_100_110
-- name    : OpenProblems.QEDM045Aux.long_arc_100_110
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:10:12.782575+00:00
-- url     : https://prove2.me/theorems/93b9b5ee-d49d-5405-bd71-3c5a146e6a40
-- title:
--   Symmetric ABC long return, rectangles 100 to 110
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 100 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 110, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 11 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_100_110 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6503926131543171/562949953421312),(-3424545848982195/281474976710656),(6167440230136071/562949953421312)]
    let inA : R3 := ![(-1004039384467579/604462909807314587353088),(525645254650861/604462909807314587353088),(3384050258250513/4835703278458516698824704)]
    let inB : R3 := ![(-4475551132673895/604462909807314587353088),(2822746082438927/302231454903657293676544),(5079542284053529/604462909807314587353088)]
    let ix : R3 := ![(-263958198357830241706165889323896072054752164211981287424/266407850217977010263264259814377447438677490017),(-505454363854694729858060723500523348441677055149381517312/1332039251089885051316321299071887237193387450085),(-601088296269326660556841861193470433117168173134735474688/1332039251089885051316321299071887237193387450085)]
    let dst : R3 := ![(6833973042066609/562949953421312),(-7096467039912951/562949953421312),(6938181828697457/562949953421312)]
    let b0 : R3 := ![(-1342425341255053/19342813113834066795298816),(-7294837246710925/19342813113834066795298816),(729652157400705/2417851639229258349412352)]
    let b1 : R3 := ![(-358393647236771/18889465931478580854784),(6150843465176179/302231454903657293676544),(8557415103894373/2417851639229258349412352)]
    let mx : R3 := ![(-2068707851157915061031862762665465789754294514975225413632/2126940073137868616971158400537618322700988315251),(-2523204088541120541252308855518405198395519181632380600320/2126940073137868616971158400537618322700988315251),(1139672920823438031395477818103417371418990855689491972096/708980024379289538990386133512539440900329438417)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
