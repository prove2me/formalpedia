-- Prove2me | Theorems.hex_cd.hex_cf.Thm_OpenProblems_QEDM045Aux_long_arc_670_680
-- name    : OpenProblems.QEDM045Aux.long_arc_670_680
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:32.211574+00:00
-- url     : https://prove2.me/theorems/cdcfe8cc-8601-51cc-a3c5-dbca9360453c
-- title:
--   Symmetric ABC long return, rectangles 670 to 680
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 670 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 680, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 68 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_670_680 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(491800639174765/8796093022208),(-4685940138859981/70368744177664),(4599586729360885/70368744177664)]
    let inA : R3 := ![(1520575586974239/604462909807314587353088),(5779469216048435/1208925819614629174706176),(6448252808236005/1208925819614629174706176)]
    let inB : R3 := ![(8731819821525889/4835703278458516698824704),(2880417237232723/2417851639229258349412352),(7428374260094599/4835703278458516698824704)]
    let ix : R3 := ![(-201874321618433451831413009047775532874098613087474024448/855547169398204396896131510960314951667801192121),(50540430474282453742514598623876101222321342868870922240/285182389799401465632043836986771650555933730707),(119711932804782207655489580816136271394104262726304923648/855547169398204396896131510960314951667801192121)]
    let dst : R3 := ![(3911067166922841/70368744177664),(-4873949777760241/70368744177664),(4792671317270105/70368744177664)]
    let b0 : R3 := ![(-2679091974823577/604462909807314587353088),(-8494007367246739/38685626227668133590597632),(3313018163882891/2417851639229258349412352)]
    let b1 : R3 := ![(-8301567247799203/4835703278458516698824704),(6500266864973881/1208925819614629174706176),(5215880738547955/1208925819614629174706176)]
    let mx : R3 := ![(-5575735293643262494215658755905142210073979238621070229504/25781302148896684446238603422944722755675154361295),(-2131875787128717084498127657734861295723729783795291783168/25781302148896684446238603422944722755675154361295),(438262736414203942518186903726811544892186112241325572096/25781302148896684446238603422944722755675154361295)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
