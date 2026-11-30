-- Prove2me | Theorems.hex_99.hex_84.Thm_CityLWE_decisionHard_implies_searchHard
-- name    : CityLWE.decisionHard_implies_searchHard
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-27T21:29:54.071359+00:00
-- url     : https://prove2.me/theorems/9984d232-a8e3-40e4-bcd2-85393451782c
-- title:
--   Distinguishing LWE using a secret-recovery algorithm
-- statement:
--   Let the dimension equal the security parameter. Let the prime modulus be unary polynomial-time computable and polynomially bounded in the dimension. Fix any family of modular error laws. If every uniform polynomial-time distinguisher has negligible advantage for every allowed sample schedule, every uniform polynomial-time solver has negligible exact recovery probability for every such schedule. The error law can be arbitrary.
-- source:
--   Cryptology City, Learning with errors, Assumption and Search LWE. https://cryptology.city/Assumptions/learning-with-errors The arbitrary-error extension uses a two-block masked agreement test.

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem decisionHard_implies_searchHard (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n))) :
    DecisionHard id q χ → SearchHard id q χ := by sorry
end CityLWE
