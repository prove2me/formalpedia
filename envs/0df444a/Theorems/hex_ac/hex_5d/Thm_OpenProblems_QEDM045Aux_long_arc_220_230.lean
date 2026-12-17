-- Prove2me | Theorems.hex_ac.hex_5d.Thm_OpenProblems_QEDM045Aux_long_arc_220_230
-- name    : OpenProblems.QEDM045Aux.long_arc_220_230
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:14.805572+00:00
-- url     : https://prove2.me/theorems/ac5d5022-fb25-5008-ad93-04d187f83358
-- title:
--   Symmetric ABC long return, rectangles 220 to 230
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 220 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 230, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 23 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_220_230 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6917257219510115/281474976710656),(-775143284253605/35184372088832),(5860316292384357/281474976710656)]
    let inA : R3 := ![(294588295697071/151115727451828646838272),(2674743260321069/1208925819614629174706176),(5945112207067145/2417851639229258349412352)]
    let inB : R3 := ![(7627928289185403/1208925819614629174706176),(1606392551551705/604462909807314587353088),(7983793420176871/2417851639229258349412352)]
    let ix : R3 := ![(-1774816757669012820861638373246251543590657186560858914816/5329649991672043178241423687655673226883052000437),(1929177501135892580384458841237845974249868956399105474560/5329649991672043178241423687655673226883052000437),(1838760556730313728684047788617016753677205977673421029376/5329649991672043178241423687655673226883052000437)]
    let dst : R3 := ![(212115470905589/8796093022208),(-1764729161046509/70368744177664),(3361391299645801/140737488355328)]
    let b0 : R3 := ![(-4710545442463903/2417851639229258349412352),(42005165974065/75557863725914323419136),(3291800781165315/4835703278458516698824704)]
    let b1 : R3 := ![(-8052426423797925/1208925819614629174706176),(2907815108660713/302231454903657293676544),(713849673453139/75557863725914323419136)]
    let mx : R3 := ![(-708260852119904746387372549215836654109636083725094617088/1079593435703501848473562269465437040012059339017),(-288779059571451363553898378252766502134495042952258125824/1079593435703501848473562269465437040012059339017),(-205256270839270963585962738782926358636646382464504168448/1079593435703501848473562269465437040012059339017)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
