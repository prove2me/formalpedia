-- Prove2me | Theorems.hex_d1.hex_19.Thm_OpenProblems_QEDM045Aux_short_arc_72_80
-- name    : OpenProblems.QEDM045Aux.short_arc_72_80
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:18.455695+00:00
-- url     : https://prove2.me/theorems/d119dbc2-f097-554d-936e-f5510e75b531
-- title:
--   Symmetric ABC short return, rectangles 72 to 80
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 72 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 80. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 10 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_72_80 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5013685515987983/562949953421312),(-1521418800683605/281474976710656),(5470216349008605/562949953421312)]
    let inA : R3 := ![(196115859333277/18889465931478580854784),(1947607743513473/151115727451828646838272),(-7061521359470503/302231454903657293676544)]
    let inB : R3 := ![(-1106436397171051/1208925819614629174706176),(-13030228594717/18889465931478580854784),(-871702692911677/38685626227668133590597632)]
    let ix : R3 := ![(-2590815252721929620414172016062612423678972566614048768/724864283436502906331104860442217078664007736655),(4408977510568088587123587242917574929719089403315355648/724864283436502906331104860442217078664007736655),(-901310064024019017771000555609823704611604236297306112/21965584346560694131245601831582335717091143535)]
    let dst : R3 := ![(3076438660763769/281474976710656),(-2124841380792903/281474976710656),(4619216321855195/562949953421312)]
    let b0 : R3 := ![(6899562088241561/604462909807314587353088),(6474580628903019/1208925819614629174706176),(8248760967271977/1208925819614629174706176)]
    let b1 : R3 := ![(-3072352136966027/19342813113834066795298816),(1238106164227799/4835703278458516698824704),(-5126050230863375/9671406556917033397649408)]
    let mx : R3 := ![(48950143900611525226784802047105426447782101622328393728/815243241244344746221463712110434122825421795795),(41217414994451275364563615532378702058256206292515291136/815243241244344746221463712110434122825421795795),(1048254712201152620373783193536455776065202680917655552/163048648248868949244292742422086824565084359159)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
