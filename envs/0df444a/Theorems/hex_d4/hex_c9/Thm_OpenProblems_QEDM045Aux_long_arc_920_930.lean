-- Prove2me | Theorems.hex_d4.hex_c9.Thm_OpenProblems_QEDM045Aux_long_arc_920_930
-- name    : OpenProblems.QEDM045Aux.long_arc_920_930
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:10.351502+00:00
-- url     : https://prove2.me/theorems/d4c9bf80-ee7b-506e-b4da-b7388c551621
-- title:
--   Symmetric ABC long return, rectangles 920 to 930
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 920 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 930, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 93 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_920_930 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5705505954087541/70368744177664),(-398214137066681/4398046511104),(1572537448614379/17592186044416)]
    let inA : R3 := ![(3951359096605625/604462909807314587353088),(4946520237387497/302231454903657293676544),(6151270270496881/302231454903657293676544)]
    let inB : R3 := ![(5657149890428417/4835703278458516698824704),(7030936813862213/19342813113834066795298816),(-2048270743467831/38685626227668133590597632)]
    let ix : R3 := ![(-16607185039491568488698988923471831533542655202766618624/3216924430778059898736456931581480468050391305417),(69149291901805053751185631707388463600530279784559673344/3216924430778059898736456931581480468050391305417),(107785518424266198341021910837358398419988281809153556480/3216924430778059898736456931581480468050391305417)]
    let dst : R3 := ![(5682084695644603/70368744177664),(-3282348841065665/35184372088832),(1619590118794989/17592186044416)]
    let b0 : R3 := ![(-4154273819832287/604462909807314587353088),(7045695186831747/1208925819614629174706176),(2730361464848489/604462909807314587353088)]
    let b1 : R3 := ![(-3237065898492681/4835703278458516698824704),(6810832941476311/4835703278458516698824704),(1525100820407523/1208925819614629174706176)]
    let mx : R3 := ![(-197460761867989193311020318753572546949538520119396794368/857197034915407890096244781100415913858457009853),(-33882775940986131705921844082119348113922373618692521984/857197034915407890096244781100415913858457009853),(-66950257737155259814914630949576965305968929321571581952/857197034915407890096244781100415913858457009853)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
