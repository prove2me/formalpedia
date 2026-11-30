-- Prove2me | Theorems.hex_d3.hex_dc.Thm_CityLWE_prime_search_decision_equivalence
-- name    : CityLWE.prime_search_decision_equivalence
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-27T21:59:04.250211+00:00
-- url     : https://prove2.me/theorems/d3dcfbda-3b79-497f-a590-7c8a107b5afc
-- title:
--   Equivalence of search and decision LWE at polynomial prime moduli
-- statement:
--   Let the dimension equal the security parameter. Let the prime modulus be unary polynomial-time computable and polynomially bounded in the dimension. Fix any family of modular error laws. Search hardness and decision hardness are equivalent, with uniform classical machines and efficiently computed sample counts. Each reduction may increase the number of independent samples sharing the same secret.
-- source:
--   Cryptology City, Learning with errors, Assumption and Search LWE. https://cryptology.city/Assumptions/learning-with-errors Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Lemmas 4.1 and 4.2. https://cims.nyu.edu/~regev/papers/qcrypto.pdf The converse here uses a two-block masked agreement test.

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem prime_search_decision_equivalence (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n))) :
    SearchHard id q χ ↔ DecisionHard id q χ := by sorry
end CityLWE
