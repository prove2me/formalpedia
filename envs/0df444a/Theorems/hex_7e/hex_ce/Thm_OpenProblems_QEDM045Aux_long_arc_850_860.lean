-- Prove2me | Theorems.hex_7e.hex_ce.Thm_OpenProblems_QEDM045Aux_long_arc_850_860
-- name    : OpenProblems.QEDM045Aux.long_arc_850_860
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:27.910483+00:00
-- url     : https://prove2.me/theorems/7ececcbf-2c3e-53dc-997e-c43fa61ebaf0
-- title:
--   Symmetric ABC long return, rectangles 850 to 860
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 850 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 860, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 86 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_850_860 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5225176437891115/70368744177664),(-1468840032203731/17592186044416),(1463893619353247/17592186044416)]
    let inA : R3 := ![(358393647236771/18889465931478580854784),(8557415103894373/2417851639229258349412352),(6150843465176179/302231454903657293676544)]
    let inB : R3 := ![(1342425341255053/19342813113834066795298816),(729652157400705/2417851639229258349412352),(-7294837246710925/19342813113834066795298816)]
    let ix : R3 := ![(32604417475711403802691435898113247875431776938203545600/1063470036568934342834017431223548520202606333223),(5426899190803521156762845390701708190359476227884974080/354490012189644780944672477074516173400868777741),(19027561606041242128974591175209185426664910504715091968/1063470036568934342834017431223548520202606333223)]
    let dst : R3 := ![(5266432301706545/70368744177664),(-2985851414317549/35184372088832),(2943248197578279/35184372088832)]
    let b0 : R3 := ![(4475551132673895/604462909807314587353088),(5079542284053529/604462909807314587353088),(2822746082438927/302231454903657293676544)]
    let b1 : R3 := ![(1004039384467579/604462909807314587353088),(3384050258250513/4835703278458516698824704),(525645254650861/604462909807314587353088)]
    let mx : R3 := ![(-233692302805154820144797782962050935796899679481066684416/2664078502179770249442599661107770949292158456377),(253944696506775037046528973681718439654031178738018811904/2664078502179770249442599661107770949292158456377),(242018876349239437228789770112019179196399357647986360320/2664078502179770249442599661107770949292158456377)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
