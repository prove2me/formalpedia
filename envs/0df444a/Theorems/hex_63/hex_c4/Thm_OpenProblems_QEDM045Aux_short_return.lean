-- Prove2me | Theorems.hex_63.hex_c4.Thm_OpenProblems_QEDM045Aux_short_return
-- name    : OpenProblems.QEDM045Aux.short_return
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:19:59.631485+00:00
-- url     : https://prove2.me/theorems/63c4b1bd-e098-5c10-a857-d6f94bec360c
-- title:
--   Symmetric ABC flow: short return with winding (2, −2, 2)
-- statement:
--   For any symmetric ABC flow, every continuous left-to-right crossing of the specified entrance strip contains a closed subinterval whose points advance to a continuous left-to-right crossing of the specified destination rectangle. Each flight time belongs to [31.655934, 31.655960] and may depend on the path parameter. The destination has winding (2, −2, 2). The formal statement fixes the lifts, widths and horizontal coordinates exactly. A candidate verification uses 128 successive transverse crossings.
-- source:
--   Explicit geometric subproblem of QED-M045, https://floration.github.io/QED/#QED-M045. Original construction using the three-sample crossing criterion.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_return (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
    let inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
    let inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
    let ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
    let dst : R3 := ![(2652839157010665/1125899906842624)+(4)*Real.pi,(3476234512995255/2251799813685248)+(-4)*Real.pi,(7013353389009475/2251799813685248)+(4)*Real.pi]
    let b0 : R3 := ![(3518400145354931/281474976710656000000000),(-6543738066638963/1125899906842624000000000),(-4572521526693703/562949953421312000000000)]
    let b1 : R3 := ![(-3518400145354931/1801439850948198400000000),(-4572521526693703/3602879701896396800000000),(-6543738066638963/7205759403792793600000000)]
    let mx : R3 := ![(18592358998672194186536725601781620750306770944000000000/472743923897766407709217346316139545827191290989),(-45734654441806367479821699642177228381632856064000000000/1418231771693299223127652038948418637481573872967),(-56044254156292002605652968852698406222318010368000000000/1418231771693299223127652038948418637481573872967)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc (31.655934 : ℝ) 31.655960, Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
