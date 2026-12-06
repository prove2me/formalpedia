-- Prove2me | Theorems.hex_9d.hex_fd.Thm_ssc_cover_input_cost
-- name    : ssc_cover_input_cost
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:42.080585+00:00
-- url     : https://prove2.me/theorems/9dfdae9f-8e36-5ddd-8816-0d111d292d3a
-- title:
--   The input-size polynomial is absorbed in the stated k-Set Cover exponent
-- statement:
--   Distinct input sets of size at most k number at most (n+1)^k. For epsilon at most a third, every degree-d polynomial power of the actual incidence-matrix encoding length plus two is bounded by two to 160d times the promised cover exponent.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.3, the input polynomial in Theorem 1.1, p. 10

import Definitions.hex_28.hex_9f.Def_SscInputs

theorem ssc_cover_input_cost {n m k : ℕ} (hn : 2≤n) (hk : 0<k) (sets : Fin m → Finset (Fin n))
    (distinct : Function.Injective sets) (small : ∀ i, (sets i).card≤k) (d : ℕ)
    (range : Ssc.epsilon k n ≤ 1/3) :
    m≤(n+1)^k ∧
      ((((Ssc.encodeCover k sets).length+2:ℕ):ℝ)^d) ≤
        (2:ℝ)^((160*(d:ℝ))*Ssc.coverExponent k n) := by sorry
