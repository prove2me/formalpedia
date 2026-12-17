-- Prove2me | Theorems.hex_be.hex_d6.Thm_OpenProblems_QEDM045Aux_long_arc_930_940
-- name    : OpenProblems.QEDM045Aux.long_arc_930_940
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:27.759857+00:00
-- url     : https://prove2.me/theorems/bed6a82d-e6be-5e71-8514-54b0d270972b
-- title:
--   Symmetric ABC long return, rectangles 930 to 940
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 930 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 940, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 94 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_930_940 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5682084695644603/70368744177664),(-3282348841065665/35184372088832),(1619590118794989/17592186044416)]
    let inA : R3 := ![(-4154273819832287/604462909807314587353088),(7045695186831747/1208925819614629174706176),(2730361464848489/604462909807314587353088)]
    let inB : R3 := ![(-3237065898492681/4835703278458516698824704),(6810832941476311/4835703278458516698824704),(1525100820407523/1208925819614629174706176)]
    let ix : R3 := ![(-197460761867989193311020318753572546949538520119396794368/857197034915407890096244781100415913858457009853),(-33882775940986131705921844082119348113922373618692521984/857197034915407890096244781100415913858457009853),(-66950257737155259814914630949576965305968929321571581952/857197034915407890096244781100415913858457009853)]
    let dst : R3 := ![(5697685185293219/70368744177664),(-6647316957493065/70368744177664),(6591105520111419/70368744177664)]
    let b0 : R3 := ![(-4355182222642241/2417851639229258349412352),(-1502866804920801/604462909807314587353088),(679705561549359/302231454903657293676544)]
    let b1 : R3 := ![(-7169329169711489/2417851639229258349412352),(3316912185022987/604462909807314587353088),(2403200469156507/4835703278458516698824704)]
    let mx : R3 := ![(-283957180264148061179236418819675206671489667593106620416/1593952777433747292940564252502941486098955426619),(-179099036824053672965728732004395229515702497134837235712/1593952777433747292940564252502941486098955426619),(849968080206926486305896488384133115345607293900597231616/4781858332301241878821692757508824458296866279857)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
