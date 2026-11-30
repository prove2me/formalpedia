-- Prove2me | Theorems.hex_86.hex_cd.Thm_ClassNumberFormula_ideal_count_mul_of_coprime
-- name    : ClassNumberFormula.ideal_count_mul_of_coprime
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:02:30.151602+00:00
-- url     : https://prove2.me/theorems/86cd95da-27a6-5937-bb62-d7ff90af5e54
-- title:
--   Ideal-norm counts multiply over coprime arguments
-- statement:
--   For any number field $K$ and coprime positive integers $m,n$,
--
--   $$
--   \#\{I:N(I)=mn\}=\#\{I:N(I)=m\}\,\#\{I:N(I)=n\}.
--   $$
--
--   Unique factorization of ideals into primes of pairwise coprime norms, together with the Chinese Remainder Theorem, gives the bijection.
--
--   **Formalization Note** Both sides are coerced to $\mathbb C$ for use in $L$-series coefficient comparisons.
-- source:
--   Mission 'Class Number Formula' (cc969585); Davenport GTM74 Ch.6; Wikipedia Class number formula rev 1366411311; hexagon:2611.01108v1

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem ideal_count_mul_of_coprime (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} : ℂ) =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ) *
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) := by sorry

end ClassNumberFormula
