-- Prove2me | Theorems.hex_6c.hex_5f.Thm_OpenProblems_QEDM045Aux_long_arc_890_900
-- name    : OpenProblems.QEDM045Aux.long_arc_890_900
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:26.171357+00:00
-- url     : https://prove2.me/theorems/6c5fd8ef-a1ea-5550-bfc4-fe92e97d88df
-- title:
--   Symmetric ABC long return, rectangles 890 to 900
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 890 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 900, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 90 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_890_900 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2730875369766009/35184372088832),(-6058830120137077/70368744177664),(6376190070917793/70368744177664)]
    let inA : R3 := ![(131610252136787/37778931862957161709568),(-7003714126848793/19342813113834066795298816),(-4635658402575407/2417851639229258349412352)]
    let inB : R3 := ![(-1865397708719099/302231454903657293676544),(-1391956543485823/151115727451828646838272),(2696427038349947/2417851639229258349412352)]
    let ix : R3 := ![(3269496690273756704851593277666890098944142655453178888192/16678553441130489474989046001336164297116904251117),(-2468299330351839123004452203040893579273572576505708412928/16678553441130489474989046001336164297116904251117),(-2292275407833882659088758124061622427355425878104048926720/16678553441130489474989046001336164297116904251117)]
    let dst : R3 := ![(1369082584131109/17592186044416),(-762834145216847/8796093022208),(6426697946178265/70368744177664)]
    let b0 : R3 := ![(4208279754235769/151115727451828646838272),(-2368533892423369/302231454903657293676544),(-529977024364539/18889465931478580854784)]
    let b1 : R3 := ![(-4583226807839793/4835703278458516698824704),(-4659827335007567/9671406556917033397649408),(-5579647899664407/19342813113834066795298816)]
    let mx : R3 := ![(4190224066263568616666782121432331349252782538350395392/368190061372293003331137708378688807239137700753),(-3453494864013445551656117604979515185982858992526819328/368190061372293003331137708378688807239137700753),(-1846006043230528488782649582049843879463334975820005376/84966937239759923845647163472005109362877930943)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
