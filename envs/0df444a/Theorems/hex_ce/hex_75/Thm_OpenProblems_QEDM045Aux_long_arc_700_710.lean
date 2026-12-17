-- Prove2me | Theorems.hex_ce.hex_75.Thm_OpenProblems_QEDM045Aux_long_arc_700_710
-- name    : OpenProblems.QEDM045Aux.long_arc_700_710
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:36.841758+00:00
-- url     : https://prove2.me/theorems/ce75a35d-5d72-500c-8df8-72021175d6d1
-- title:
--   Symmetric ABC long return, rectangles 700 to 710
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 700 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 710, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 71 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_700_710 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2070112331551005/35184372088832),(-1184332253552609/17592186044416),(1265342606386165/17592186044416)]
    let inA : R3 := ![(544664781002533/151115727451828646838272),(-5288389106803297/4835703278458516698824704),(-8845407902427871/4835703278458516698824704)]
    let inB : R3 := ![(-1108178772014499/151115727451828646838272),(-8924066805359863/1208925819614629174706176),(-2502618522147517/1208925819614629174706176)]
    let ix : R3 := ![(187472998328925430326676208451811435049228626047992332288/1104853874861004978186057317516508123366241150091),(-144710850211800866832827289548320647611304405256105885696/1104853874861004978186057317516508123366241150091),(-148092679152566764340718616735229259599572205702368722944/1104853874861004978186057317516508123366241150091)]
    let dst : R3 := ![(4154795169929185/70368744177664),(-2393923342239773/35184372088832),(2552601373018119/35184372088832)]
    let b0 : R3 := ![(7086103215993039/302231454903657293676544),(2565791879607235/604462909807314587353088),(-1322099600137037/37778931862957161709568)]
    let b1 : R3 := ![(-8867747179256613/9671406556917033397649408),(-4880716386296277/9671406556917033397649408),(-7368765494152005/77371252455336267181195264)]
    let mx : R3 := ![(51611289471189138871089105407481956206538568512168787968/11117909556347365245340614976166143721431457617323),(-39439449937479346177377531834953062051845040196332552192/11117909556347365245340614976166143721431457617323),(-287899618746202559826014517196063119733511655278111621120/11117909556347365245340614976166143721431457617323)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
