-- Prove2me | Theorems.hex_cb.hex_7c.Thm_OpenProblems_QEDM045Aux_long_arc_140_150
-- name    : OpenProblems.QEDM045Aux.long_arc_140_150
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:42.037686+00:00
-- url     : https://prove2.me/theorems/cb7c1594-f4a9-593b-9930-8ff1c37b4aaa
-- title:
--   Symmetric ABC long return, rectangles 140 to 150
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 140 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 150, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 15 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_140_150 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(4465441632391343/281474976710656),(-6994127012557801/562949953421312),(4385012382296361/281474976710656)]
    let inA : R3 := ![(7705192230376799/2417851639229258349412352),(6545551190581393/1208925819614629174706176),(-3783485744799861/1208925819614629174706176)]
    let inB : R3 := ![(-2713084810841219/2417851639229258349412352),(-90281544612747/151115727451828646838272),(-6514973620261937/9671406556917033397649408)]
    let ix : R3 := ![(3887506481475873342228930462218249556316576132183883776/235276741159961570758712685756826063733562632515),(4948049805351962628346664154568252645857842654179491840/47055348231992314151742537151365212746712526503),(-28417331411952075357387247211219190431586971259919925248/235276741159961570758712685756826063733562632515)]
    let dst : R3 := ![(5109669749275585/281474976710656),(-8414438075405169/562949953421312),(1956062891664759/140737488355328)]
    let b0 : R3 := ![(2102499222946521/1208925819614629174706176),(728170835649219/302231454903657293676544),(4251766678774179/604462909807314587353088)]
    let b1 : R3 := ![(8531538272945327/2417851639229258349412352),(8541907154495019/4835703278458516698824704),(-2454807959914079/1208925819614629174706176)]
    let mx : R3 := ![(150100314752714293664294945897671156716281298505158361088/3545062369204303271311757147882406876658932210441),(169944502660714078063094087312715538774478671128196808704/3545062369204303271311757147882406876658932210441),(408669780779200832669291360859984403314596024147570065408/3545062369204303271311757147882406876658932210441)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
