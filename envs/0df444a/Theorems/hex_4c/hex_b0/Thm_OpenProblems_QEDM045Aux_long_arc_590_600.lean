-- Prove2me | Theorems.hex_4c.hex_b0.Thm_OpenProblems_QEDM045Aux_long_arc_590_600
-- name    : OpenProblems.QEDM045Aux.long_arc_590_600
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:25.904389+00:00
-- url     : https://prove2.me/theorems/4cb0b09c-12c1-5bad-b54e-f832c3c648a4
-- title:
--   Symmetric ABC long return, rectangles 590 to 600
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 590 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 600, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 60 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_590_600 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6727142665888409/140737488355328),(-1001678593939063/17592186044416),(4162552498560287/70368744177664)]
    let inA : R3 := ![(3144422670087561/302231454903657293676544),(3387080441507493/302231454903657293676544),(-1763820731576773/1208925819614629174706176)]
    let inB : R3 := ![(-6439411547388011/19342813113834066795298816),(-5686311825935101/154742504910672534362390528),(-3529125346037725/9671406556917033397649408)]
    let ix : R3 := ![(354888521618293333158372518975575846566614884614164971520/11516654375587324518208681680619067364613596546299),(647534661245171372739733958587724577356219093152211927040/11516654375587324518208681680619067364613596546299),(-388982180452936985225164357744257550108979620763735687168/11516654375587324518208681680619067364613596546299)]
    let dst : R3 := ![(109187693770259/2199023255552),(-1039685742491447/17592186044416),(2039059543386695/35184372088832)]
    let b0 : R3 := ![(4275914327037161/1208925819614629174706176),(359341726784321/37778931862957161709568),(7754330992136623/604462909807314587353088)]
    let b1 : R3 := ![(291784004963167/151115727451828646838272),(5845627754968089/9671406556917033397649408),(-7887132838347359/38685626227668133590597632)]
    let mx : R3 := ![(-61213231474039101688220510282894106432782789830336577536/13368277095236925769933020799809283576049195342217),(13398812246322908411686395313669769395450927348671578112/405099305916270477876758206054826775031793798249),(731115258637721608680629959130774943969391665979070611456/13368277095236925769933020799809283576049195342217)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
