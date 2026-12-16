-- Prove2me | Theorems.hex_a3.hex_b2.Thm_OpenProblems_QEDM045Aux_first_crossing
-- name    : OpenProblems.QEDM045Aux.first_crossing
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T18:00:38.688572+00:00
-- url     : https://prove2.me/theorems/a3b2969d-008d-5f5d-84f4-fda7656b9c5d
-- title:
--   Symmetric ABC flow: first certified local rectangle crossing
-- statement:
--   Prove one explicit crossing for the unit ABC flow, the first local step of the short branch proposed for QED-M045. The statement fixes rational coordinates and defines a rectangle as $p+ua+vb$ with $|u|,|v|\le1$. The input horizontal functional is ix about p0 and the output horizontal functional is mx about dst. They are the dual horizontal rows of the respective transverse frames.
--
--   Construct a continuous map on the input rectangle along the ABC flow with flight times within $10^{-7}$ of $h=0.24731208520790207$ (the exact binary rational is in the statement). On the left input face the output horizontal coordinate must be at most −1, and on the right at least 1. Wherever that coordinate lies in [−1,1], the image must belong to the destination rectangle. All of these conditions must hold for every point of the specified input rectangle and for every flow satisfying IsABCFlow.
--
--   This is a single local test toward OpenProblems.QEDM045Aux.rectangle_chains. It does not assert the existence of either entire chain.
-- source:
--   Explicit local calculation for OpenProblems.QEDM045.claim. Original reduction for QED-M045, https://floration.github.io/QED/#QED-M045. First test for the proposed 128-step branch.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem first_crossing (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let box := fun p a b : R3 => {x : R3 | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = p + u • a + v • b}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
    let inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
    let inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
    let dst : R3 := ![(2668144838096103/1125899906842624),(1655296579072493/1125899906842624),(3586284880343995/1125899906842624)]
    let b0 : R3 := ![(1516329755333187/604462909807314587353088),(-1394807195170527/1208925819614629174706176),(-4260823452511677/2417851639229258349412352)]
    let b1 : R3 := ![(-5930396359925283/604462909807314587353088),(-7198608646055805/1208925819614629174706176),(-2691151904399991/604462909807314587353088)]
    let ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
    let mx : R3 := ![(14121659126404257628073674557110956907401873269968601088/76232713743407726829933516293908190729215696029),(-11662613510119508553048001009624774617178811426934882304/76232713743407726829933516293908190729215696029),(-15521138210839687432190217466288820539075565318658064384/76232713743407726829933516293908190729215696029)]
    let h : ℝ := 8910356918292225/36028797018963968
    let r : ℝ := 1/10^7
    ∃ F : R3 → R3, ContinuousOn F (box p0 inA inB) ∧
    ∀ x ∈ box p0 inA inB,
      (dot ix (x-p0) = -1 → dot mx (F x-dst) ≤ -1) ∧
      (dot ix (x-p0) = 1 → 1 ≤ dot mx (F x-dst)) ∧
      (|dot mx (F x-dst)| ≤ 1 → F x ∈ box dst b0 b1) ∧
      ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x := by sorry
end OpenProblems.QEDM045Aux
