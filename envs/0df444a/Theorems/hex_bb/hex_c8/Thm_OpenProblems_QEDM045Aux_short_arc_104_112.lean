-- Prove2me | Theorems.hex_bb.hex_c8.Thm_OpenProblems_QEDM045Aux_short_arc_104_112
-- name    : OpenProblems.QEDM045Aux.short_arc_104_112
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:11.273342+00:00
-- url     : https://prove2.me/theorems/bbc8a788-9f14-5c13-8b5b-9307d21626a9
-- title:
--   Symmetric ABC short return, rectangles 104 to 112
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 104 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 112. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 14 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_104_112 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(1632113951012337/140737488355328),(-7156983428108429/562949953421312),(1626693065655233/140737488355328)]
    let inA : R3 := ![(-5987520892975819/1208925819614629174706176),(-2167899342098999/9671406556917033397649408),(3720767916411205/2417851639229258349412352)]
    let inB : R3 := ![(-3733335810060549/2417851639229258349412352),(1452966273573859/302231454903657293676544),(292099241925959/75557863725914323419136)]
    let ix : R3 := ![(-1247788670390174082660668649027778594370904998595520364544/6433850115771377080702839490900798227863359894777),(-477488610703026945313945369819508312845838212497032609792/6433850115771377080702839490900798227863359894777),(95406856256030349425909933180522169323681078223554215936/6433850115771377080702839490900798227863359894777)]
    let dst : R3 := ![(7111318463525767/562949953421312),(-6876420025191031/562949953421312),(905744198182549/70368744177664)]
    let b0 : R3 := ![(3886252210758117/9671406556917033397649408),(-6483997651984187/4835703278458516698824704),(391523546405503/604462909807314587353088)]
    let b1 : R3 := ![(-5454582764147405/1208925819614629174706176),(3260609066359035/1208925819614629174706176),(5118605420434265/2417851639229258349412352)]
    let mx : R3 := ![(-14709618636638151702979541938114578421603541904374366208/163048648248870570299702541102149979662111058655),(-87377400848649877836555246144737792452067815391278137344/163048648248870570299702541102149979662111058655),(15994099666470741469983174883228484133864633318305169408/32609729649774114059940508220429995932422211731)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
