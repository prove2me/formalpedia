-- Prove2me | Theorems.hex_78.hex_63.Thm_OpenProblems_QEDM045Aux_long_arc_20_30
-- name    : OpenProblems.QEDM045Aux.long_arc_20_30
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:47.305853+00:00
-- url     : https://prove2.me/theorems/78631e67-ab52-556e-8d9e-8bf4d3139b5a
-- title:
--   Symmetric ABC long return, rectangles 20 to 30
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 20 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 30, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 3 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_20_30 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(3053903062849779/562949953421312),(-2424437396651003/1125899906842624),(3050108797089319/2251799813685248)]
    let inA : R3 := ![(7169329169711489/2417851639229258349412352),(2403200469156507/4835703278458516698824704),(3316912185022987/604462909807314587353088)]
    let inB : R3 := ![(4355182222642241/2417851639229258349412352),(679705561549359/302231454903657293676544),(-1502866804920801/604462909807314587353088)]
    let ix : R3 := ![(7201298702950629785530421051040862816159337188675289088/66414699059739479769239707042531507352051221999),(9028219387102611441878918729236544398411805974501261312/199244097179218439307719121127594522056153665997),(7939334745139429464116696905764656080340564306007425024/66414699059739479769239707042531507352051221999)]
    let dst : R3 := ![(6357413960077413/1125899906842624),(-8456716231108805/2251799813685248),(2846962804332427/1125899906842624)]
    let b0 : R3 := ![(3237065898492681/4835703278458516698824704),(1525100820407523/1208925819614629174706176),(6810832941476311/4835703278458516698824704)]
    let b1 : R3 := ![(4154273819832287/604462909807314587353088),(2730361464848489/604462909807314587353088),(7045695186831747/1208925819614629174706176)]
    let mx : R3 := ![(-510474718690196778515251069832602569924721865547921227776/571464689943605223673003603530135837339714461987),(384504414119548247032442749976400423471844584234170712064/571464689943605223673003603530135837339714461987),(303963113864507714026108950126911259028179182384165421056/571464689943605223673003603530135837339714461987)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
