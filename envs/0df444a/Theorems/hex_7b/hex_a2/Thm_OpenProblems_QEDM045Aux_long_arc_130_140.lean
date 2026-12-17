-- Prove2me | Theorems.hex_7b.hex_a2.Thm_OpenProblems_QEDM045Aux_long_arc_130_140
-- name    : OpenProblems.QEDM045Aux.long_arc_130_140
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:31.362532+00:00
-- url     : https://prove2.me/theorems/7ba27ab6-1baa-5805-a0ab-8a06064bed40
-- title:
--   Symmetric ABC long return, rectangles 130 to 140
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 130 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 140, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 14 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_130_140 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(8416729124874411/562949953421312),(-393062813872377/35184372088832),(2226191001352917/140737488355328)]
    let inA : R3 := ![(4684025020769605/1208925819614629174706176),(-2037546786985149/1208925819614629174706176),(-3616601362422023/1208925819614629174706176)]
    let inB : R3 := ![(-7854272404112349/1208925819614629174706176),(-4469617400862909/1208925819614629174706176),(-3345283207740475/1208925819614629174706176)]
    let ix : R3 := ![(3650874676034160105057925016469233660014736080533192704/32798902343957413177655369736348194343648490901),(-3023708083740321074768336571255753859275534352561209344/32798902343957413177655369736348194343648490901),(-4531797462634514755779879174805024630218819050982604800/32798902343957413177655369736348194343648490901)]
    let dst : R3 := ![(4465441632391343/281474976710656),(-6994127012557801/562949953421312),(4385012382296361/281474976710656)]
    let b0 : R3 := ![(7705192230376799/2417851639229258349412352),(6545551190581393/1208925819614629174706176),(-3783485744799861/1208925819614629174706176)]
    let b1 : R3 := ![(-2713084810841219/2417851639229258349412352),(-90281544612747/151115727451828646838272),(-6514973620261937/9671406556917033397649408)]
    let mx : R3 := ![(3887506481475873342228930462218249556316576132183883776/235276741159961570758712685756826063733562632515),(4948049805351962628346664154568252645857842654179491840/47055348231992314151742537151365212746712526503),(-28417331411952075357387247211219190431586971259919925248/235276741159961570758712685756826063733562632515)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
