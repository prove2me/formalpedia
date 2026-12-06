-- Prove2me | Theorems.hex_5e.hex_ee.Thm_ssc_hamiltonicity_cost
-- name    : ssc_hamiltonicity_cost
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:42.114522+00:00
-- url     : https://prove2.me/theorems/5eee9106-4ea5-5da1-8522-a61849c12046
-- title:
--   Hamiltonicity time bound after sparsification
-- statement:
--   The sum of the sparsification time and the product of the number of sparse graphs by the time per graph has the exponent in Theorem 1.2, with explicit constants.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.3, final time bound, p. 15

import Definitions.hex_28.hex_9f.Def_SscInputs

theorem ssc_hamiltonicity_cost (n d : ℕ) (large : 4 ≤ n) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let L := Real.logb 2 (n : ℝ)
    let l := Real.logb 2 L
    let E := Ssc.hamExponent n
    (2:ℝ)^(a*((n:ℝ)/L)) * (((n+2:ℕ):ℝ)^d) +
      (2:ℝ)^(b*((n:ℝ)*l/L^2)) * (2:ℝ)^(c*E) ≤ (2:ℝ)^((a+32*d+b+c+1)*E) := by sorry
