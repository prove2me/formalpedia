-- Prove2me | Theorems.hex_55.hex_4f.Thm_OpenProblems_QEDM045Aux_long_arc_480_490
-- name    : OpenProblems.QEDM045Aux.long_arc_480_490
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:18.562337+00:00
-- url     : https://prove2.me/theorems/554f515e-3176-59cf-8b38-ae2ce91488b4
-- title:
--   Symmetric ABC long return, rectangles 480 to 490
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 480 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 490, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.498531311652, 2.498533311652]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 49 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_480_490 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(94990985439835/2199023255552),(-748785335126585/17592186044416),(3747491516895767/70368744177664)]
    let inA : R3 := ![(-4908283756827501/4835703278458516698824704),(5379390258860239/2417851639229258349412352),(2908876053315975/1208925819614629174706176)]
    let inB : R3 := ![(4908283756827501/4835703278458516698824704),(2908876053315975/1208925819614629174706176),(5379390258860239/2417851639229258349412352)]
    let ix : R3 := ![(-85535198117968189712692629763931239540361060930465824768/176408049776648665047623359301527492370385125221),(11407108871403269215235224955632743071314168896995459072/176408049776648665047623359301527492370385125221),(26685511406445436010678063663058484498548941171988627456/176408049776648665047623359301527492370385125221)]
    let dst : R3 := ![(761213399485437/17592186044416),(-6295543578397703/140737488355328),(971823425612831/17592186044416)]
    let b0 : R3 := ![(-1006682123958465/604462909807314587353088),(6016190959975729/9671406556917033397649408),(-4676760738268573/2417851639229258349412352)]
    let b1 : R3 := ![(-6725380438917173/2417851639229258349412352),(1341758016746339/302231454903657293676544),(8806019698262721/604462909807314587353088)]
    let mx : R3 := ![(-314645314722690726168391351912936090237851158729581395968/841556635534035748827333294528276317180279182231),(830950082187101686086014010020499718437775167068148072448/4207783177670178744136666472641381585901395911155),(-553599110797362201481697173278255961012859558457344262144/4207783177670178744136666472641381585901395911155)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87909255344774583043/35184372088832000000) : ℝ) (87909325713518760707/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
