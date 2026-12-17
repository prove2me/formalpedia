-- Prove2me | Theorems.hex_60.hex_93.Thm_OpenProblems_QEDM045Aux_long_arc_840_850
-- name    : OpenProblems.QEDM045Aux.long_arc_840_850
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:52.539689+00:00
-- url     : https://prove2.me/theorems/6093f17c-f4e6-5d60-96b0-02bae563cf27
-- title:
--   Symmetric ABC long return, rectangles 840 to 850
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 840 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 850, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 85 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_840_850 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5048109356466821/70368744177664),(-2843016547998111/35184372088832),(1497363834813451/17592186044416)]
    let inA : R3 := ![(5812991366244117/302231454903657293676544),(1804017158612137/75557863725914323419136),(-408804366149129/9444732965739290427392)]
    let inB : R3 := ![(-2389007834672303/4835703278458516698824704),(-7202504338588499/19342813113834066795298816),(-3764439557925409/309485009821345068724781056)]
    let ix : R3 := ![(-2034222683639494396871065027917712358148761253113233408/1054345090977189937685762700753213033430110043849),(3461793160413698398856887937999756909415823825807867904/1054345090977189937685762700753213033430110043849),(-23353211368216300449839252585419023836438541315237478400/1054345090977189937685762700753213033430110043849)]
    let dst : R3 := ![(5225176437891115/70368744177664),(-1468840032203731/17592186044416),(1463893619353247/17592186044416)]
    let b0 : R3 := ![(358393647236771/18889465931478580854784),(8557415103894373/2417851639229258349412352),(6150843465176179/302231454903657293676544)]
    let b1 : R3 := ![(1342425341255053/19342813113834066795298816),(729652157400705/2417851639229258349412352),(-7294837246710925/19342813113834066795298816)]
    let mx : R3 := ![(32604417475711403802691435898113247875431776938203545600/1063470036568934342834017431223548520202606333223),(5426899190803521156762845390701708190359476227884974080/354490012189644780944672477074516173400868777741),(19027561606041242128974591175209185426664910504715091968/1063470036568934342834017431223548520202606333223)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
