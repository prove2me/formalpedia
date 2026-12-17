-- Prove2me | Theorems.hex_ce.hex_15.Thm_OpenProblems_QEDM045Aux_long_arc_110_120
-- name    : OpenProblems.QEDM045Aux.long_arc_110_120
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:34.254918+00:00
-- url     : https://prove2.me/theorems/ce15c37b-21f0-5d2a-977d-374979d7a3be
-- title:
--   Symmetric ABC long return, rectangles 110 to 120
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 110 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 120, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 12 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_110_120 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6833973042066609/562949953421312),(-7096467039912951/562949953421312),(6938181828697457/562949953421312)]
    let inA : R3 := ![(-1342425341255053/19342813113834066795298816),(-7294837246710925/19342813113834066795298816),(729652157400705/2417851639229258349412352)]
    let inB : R3 := ![(-358393647236771/18889465931478580854784),(6150843465176179/302231454903657293676544),(8557415103894373/2417851639229258349412352)]
    let ix : R3 := ![(-2068707851157915061031862762665465789754294514975225413632/2126940073137868616971158400537618322700988315251),(-2523204088541120541252308855518405198395519181632380600320/2126940073137868616971158400537618322700988315251),(1139672920823438031395477818103417371418990855689491972096/708980024379289538990386133512539440900329438417)]
    let dst : R3 := ![(8250509693460963/562949953421312),(-6025420145186415/562949953421312),(2113199522811769/140737488355328)]
    let b0 : R3 := ![(2389007834672303/4835703278458516698824704),(-3764439557925409/309485009821345068724781056),(-7202504338588499/19342813113834066795298816)]
    let b1 : R3 := ![(-5812991366244117/302231454903657293676544),(-408804366149129/9444732965739290427392),(1804017158612137/75557863725914323419136)]
    let mx : R3 := ![(32018585805063137790744181294585801026860535687659898535936/23195592001498177227159003695376791450124390910019),(-24711160092794666677752931925881722819077738783705615302656/23195592001498177227159003695376791450124390910019),(-19004974666476171376910752273176299200350237152917504131072/23195592001498177227159003695376791450124390910019)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
