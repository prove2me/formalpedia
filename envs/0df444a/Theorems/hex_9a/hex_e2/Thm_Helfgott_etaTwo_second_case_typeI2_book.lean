-- Prove2me | Theorems.hex_9a.hex_e2.Thm_Helfgott_etaTwo_second_case_typeI2_book
-- name    : Helfgott.etaTwo_second_case_typeI2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T04:56:10.252264+00:00
-- url     : https://prove2.me/theorems/9ae2ed1b-0150-5eef-a099-a5873be8b2ac
-- title:
--   Case (a)/(b), Type I′: |S_{I′}| ≤ (0.031 L²+3185.8 L+8455.3)T²
-- statement:
--   Helfgott Theorem 3.1.1, second case, half b: the S_{I'} sum with U=⌊1225T⌋, V=⌊T/3⌋ sat­isfies |S_{I'}(α,z,U,V)| ≤ (0.031 L^2 + 3185.8 L + 8455.3) T^2, L=log T. This is typeI2_second (MinorArcs/SecondTypeI2.lean:490), i.e. [H, Lemmas 4.2.8-4.2.11] with the case split |δ'|≦1/(2c₂); from TypeI2Proof.lean + TypeI2Rest.lean.
-- source:
--   Helfgott, The Ternary Goldbach Conjecture, MinorArcs/SecondTypeI2.lean (typeI2_second)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums

open Real
open Helfgott

namespace Helfgott

theorem etaTwo_second_case_typeI2_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeI2 α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)
        (Nat.floor (z ^ (1 / 3 : ℝ) / 3) : ℝ)‖ ≤
      (0.031 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3185.8 * Real.log (z ^ (1 / 3 : ℝ)) + 8455.3) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by sorry

end Helfgott
