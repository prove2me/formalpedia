-- Prove2me | Theorems.hex_60.hex_84.Thm_OpenProblems_QEDM041_claim
-- name    : OpenProblems.QEDM041.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:45:12.407304+00:00
-- url     : https://prove2.me/theorems/6084d62a-010d-44de-9f92-033dd218860e
-- title:
--   Proof complexity of the sensitivity theorem
-- statement:
--   Let N = 2^n, K = 2^{n-1}+1, d = ⌈√n⌉ − 1. SENS_n is the CNF on main variables x_v (v ∈ {0,1}^n) and sequential-counter variables s_{i,j} (0 ≤ i ≤ N, 0 ≤ j ≤ K). It consists of (i) the counter clauses (s_{N,K}); (¬s_{0,j}) for 1 ≤ j ≤ K; (¬s_{i,j} ∨ s_{i−1,j} ∨ x_i) and (¬s_{i,j} ∨ s_{i−1,j} ∨ s_{i−1,j−1}) for 1 ≤ i ≤ N, 1 ≤ j ≤ K, with x_1,…,x_N the main variables in a fixed order; together these say ∑_v x_v ≥ K; and (ii) the clauses ¬x_v ∨ ⋁_{u∈U} ¬x_u for every v and every (d+1)-set U of neighbours of v. Its size is N^{O(1)}: Θ(N·K) counter clauses plus N^{1+o(1)} neighbourhood clauses. It is unsatisfiable by Huang's theorem. Does SENS_n have refutations of size N^{O(1)} in (a) resolution, (b) cutting planes (size counted in bits), or (c) sum-of-squares of degree O(log N)? Claim: at least one of (a), (b), (c) holds. Each part is also stated separately. Lower bounds 2^{N^{Ω(1)}} are equally of interest.
-- source:
--   QED open problem QED-M041, https://floration.github.io/QED/#QED-M041

import Mathlib
import Definitions.hex_94.hex_05.Def_QED_M041

namespace OpenProblems.QEDM041
theorem claim : Claim := by sorry
end OpenProblems.QEDM041
