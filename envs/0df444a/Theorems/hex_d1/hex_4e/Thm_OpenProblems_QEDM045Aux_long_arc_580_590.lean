-- Prove2me | Theorems.hex_d1.hex_4e.Thm_OpenProblems_QEDM045Aux_long_arc_580_590
-- name    : OpenProblems.QEDM045Aux.long_arc_580_590
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:23.608977+00:00
-- url     : https://prove2.me/theorems/d14e6df1-12c4-591e-9c3f-b37b6799be05
-- title:
--   Symmetric ABC long return, rectangles 580 to 590
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 580 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 590, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 59 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_580_590 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6529894585632465/140737488355328),(-7778476119178489/140737488355328),(8428693856799751/140737488355328)]
    let inA : R3 := ![(8917399156837985/604462909807314587353088),(-5963554666074483/1208925819614629174706176),(-1035848864106089/75557863725914323419136)]
    let inB : R3 := ![(-4325107814851433/2417851639229258349412352),(-2219303760628601/2417851639229258349412352),(-748569703121019/1208925819614629174706176)]
    let ix : R3 := ![(5246619611457729514556507840226879687063009250091466752/218627672191003604555518959913414725876205203249),(-1966144769527380757011517079980240271630361045330034688/99376214632274365707054072687915784489184183295),(-43725240182665951287896551018333521793130725103185690624/1093138360955018022777594799567073629381026016245)]
    let dst : R3 := ![(6727142665888409/140737488355328),(-1001678593939063/17592186044416),(4162552498560287/70368744177664)]
    let b0 : R3 := ![(3144422670087561/302231454903657293676544),(3387080441507493/302231454903657293676544),(-1763820731576773/1208925819614629174706176)]
    let b1 : R3 := ![(-6439411547388011/19342813113834066795298816),(-5686311825935101/154742504910672534362390528),(-3529125346037725/9671406556917033397649408)]
    let mx : R3 := ![(354888521618293333158372518975575846566614884614164971520/11516654375587324518208681680619067364613596546299),(647534661245171372739733958587724577356219093152211927040/11516654375587324518208681680619067364613596546299),(-388982180452936985225164357744257550108979620763735687168/11516654375587324518208681680619067364613596546299)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
