-- Prove2me | Theorems.hex_6c.hex_79.Thm_OpenProblems_QEDM045Aux_long_arc_10_20
-- name    : OpenProblems.QEDM045Aux.long_arc_10_20
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:53.44556+00:00
-- url     : https://prove2.me/theorems/6c79a241-68de-5029-80c2-d3d3fa01f17c
-- title:
--   Symmetric ABC long return, rectangles 10 to 20
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 10 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 20, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 2 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_10_20 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(25194501894183/8796093022208),(1340860238515609/2251799813685248),(3733911382764621/1125899906842624)]
    let inA : R3 := ![(5888338608497091/2417851639229258349412352),(6391527143146229/1208925819614629174706176),(-3266214742000465/604462909807314587353088)]
    let inB : R3 := ![(-4302203985890909/2417851639229258349412352),(-3447453283779809/2417851639229258349412352),(-7233308778448901/19342813113834066795298816)]
    let ix : R3 := ![(-15392530669729252244446602609786940799069865959760068608/815304167362724785575357332784581986624094035289),(48225557214582289104436475585034492266429269826152169472/815304167362724785575357332784581986624094035289),(-110636558560096809833549643491298245878720389756598878208/815304167362724785575357332784581986624094035289)]
    let dst : R3 := ![(3053903062849779/562949953421312),(-2424437396651003/1125899906842624),(3050108797089319/2251799813685248)]
    let b0 : R3 := ![(7169329169711489/2417851639229258349412352),(2403200469156507/4835703278458516698824704),(3316912185022987/604462909807314587353088)]
    let b1 : R3 := ![(4355182222642241/2417851639229258349412352),(679705561549359/302231454903657293676544),(-1502866804920801/604462909807314587353088)]
    let mx : R3 := ![(7201298702950629785530421051040862816159337188675289088/66414699059739479769239707042531507352051221999),(9028219387102611441878918729236544398411805974501261312/199244097179218439307719121127594522056153665997),(7939334745139429464116696905764656080340564306007425024/66414699059739479769239707042531507352051221999)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
