-- Prove2me | Theorems.hex_9a.hex_64.Thm_OpenProblems_QEDM045Aux_long_arc_820_830
-- name    : OpenProblems.QEDM045Aux.long_arc_820_830
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:35.753518+00:00
-- url     : https://prove2.me/theorems/9a64c38c-b15f-5ce0-bec9-e9478f0e564f
-- title:
--   Symmetric ABC long return, rectangles 820 to 830
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 820 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 830, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 83 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_820_830 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(4963062660051605/70368744177664),(-352898735114251/4398046511104),(5868366980832381/70368744177664)]
    let inA : R3 := ![(2713084810841219/2417851639229258349412352),(-6514973620261937/9671406556917033397649408),(-90281544612747/151115727451828646838272)]
    let inB : R3 := ![(-7705192230376799/2417851639229258349412352),(-3783485744799861/1208925819614629174706176),(6545551190581393/1208925819614629174706176)]
    let ix : R3 := ![(474869749579851096445195310768332094985465718065263017984/941106964639846373649740587863148190327166020033),(-564530223582727893080348671579649483588549692887742283776/941106964639846373649740587863148190327166020033),(-46812054792728716932459268186939164559751312426135453696/941106964639846373649740587863148190327166020033)]
    let dst : R3 := ![(1256832981885035/17592186044416),(-351846084795353/4398046511104),(744563403707169/8796093022208)]
    let b0 : R3 := ![(7854272404112349/1208925819614629174706176),(-3345283207740475/1208925819614629174706176),(-4469617400862909/1208925819614629174706176)]
    let b1 : R3 := ![(-4684025020769605/1208925819614629174706176),(-3616601362422023/1208925819614629174706176),(-2037546786985149/1208925819614629174706176)]
    let mx : R3 := ![(14619483596130802542854474282839314265800965066365861888/174927479167772873953733211852139465719899741843),(-11674819971123636827765441659508769196159678376352677888/174927479167772873953733211852139465719899741843),(-12885523566434431385909558249567966990403115467914870784/174927479167772873953733211852139465719899741843)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
