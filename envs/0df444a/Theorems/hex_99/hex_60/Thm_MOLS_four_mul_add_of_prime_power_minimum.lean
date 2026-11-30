-- Prove2me | Theorems.hex_99.hex_60.Thm_MOLS_four_mul_add_of_prime_power_minimum
-- name    : MOLS.four_mul_add_of_prime_power_minimum
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T07:22:11.263134+00:00
-- url     : https://prove2.me/theorems/99602e1c-aa65-5c34-b269-81ae555ec259
-- title:
--   Orthogonal Latin squares from prime-power factors and a truncated group
-- statement:
--   Let $m$ be nonzero and assume every prime-power factor in its canonical factorization has size at least four. If $x\le m$ and there is a pair of orthogonal Latin squares of order $x$, then there is a pair at order $4m+x$. The product of finite-field transversal arrays supplies the five columns. Truncate one group to size $x$, then use the verified group and block fills. This formalization credits Bose, Shrikhande and Parker and was prepared by OpenAI Codex under Alexander Richard Towell’s direction.
-- source:
--   R. C. Bose, S. S. Shrikhande and E. T. Parker, Further Results on the Construction of Mutually Orthogonal Latin Squares and the Falsity of Euler’s Conjecture, https://doi.org/10.4153/CJM-1960-016-5. Lemmas 1 and 3 and Theorem 8(ii), pp. 190 and 197–198, with the factor argument of Theorem 10, pp. 202–203.

import Mathlib
import Definitions.hex_f7.hex_0d.Def_MOLS

theorem MOLS.four_mul_add_of_prime_power_minimum {m x : ℕ} (hm : m ≠ 0) (hx : x ≤ m)
    (hpow : ∀ p ∈ m.primeFactors, 4 ≤ p ^ m.factorization p)
    (seed : Nonempty (MOLS x)) : Nonempty (MOLS (4*m+x)) := by sorry
