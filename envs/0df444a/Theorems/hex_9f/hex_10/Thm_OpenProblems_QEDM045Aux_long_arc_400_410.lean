-- Prove2me | Theorems.hex_9f.hex_10.Thm_OpenProblems_QEDM045Aux_long_arc_400_410
-- name    : OpenProblems.QEDM045Aux.long_arc_400_410
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:41.021712+00:00
-- url     : https://prove2.me/theorems/9f1022dd-6e99-5380-964b-091f57cad093
-- title:
--   Symmetric ABC long return, rectangles 400 to 410
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 400 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 410, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 41 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_400_410 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(1490175700228579/35184372088832),(-1372081292006039/35184372088832),(5572177176051277/140737488355328)]
    let inA : R3 := ![(149219566760709/18889465931478580854784),(8439923955520761/2417851639229258349412352),(5954785941305715/1208925819614629174706176)]
    let inB : R3 := ![(-6442725148145811/9671406556917033397649408),(3818162393107707/19342813113834066795298816),(-5072322363128171/4835703278458516698824704)]
    let ix : R3 := ![(13453845297159262274656458780368350786188931148346818560/137771072736672047534200433325993965470429301311),(49966506954232449899587177391478642740210027794693881856/413313218210016142602601299977981896411287903933),(-5410019041733721633100804493217805899190321635376758784/137771072736672047534200433325993965470429301311)]
    let dst : R3 := ![(6110480218766107/140737488355328),(-5699894078215347/140737488355328),(5528430930693515/140737488355328)]
    let b0 : R3 := ![(3820691686852665/1208925819614629174706176),(2923880606975371/604462909807314587353088),(5835301011614229/1208925819614629174706176)]
    let b1 : R3 := ![(8798443082905039/2417851639229258349412352),(8948015196139141/9671406556917033397649408),(5633818665321007/9671406556917033397649408)]
    let mx : R3 := ![(-888057471163613940939140675073939087713146893214515462144/18175280605153813292685397584461960509969002567113),(2048460989027466813188694343831462360204779951561770008576/18175280605153813292685397584461960509969002567113),(2294080297359758526659958524466693512411187074872025022464/18175280605153813292685397584461960509969002567113)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
