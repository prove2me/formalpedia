-- Prove2me | Theorems.hex_d8.hex_e0.Thm_ClassNumberFormula_sum_chi_multiplicative
-- name    : ClassNumberFormula.sum_chi_multiplicative
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:21:09.187688+00:00
-- url     : https://prove2.me/theorems/d8e0adb6-0a0a-49b6-871a-2df10701c7d4
-- title:
--   Dirichlet convolution of χ is multiplicative when χ is
-- statement:
--   If $\chi$ is a Dirichlet character, then $n\mapsto\sum_{d\mid n}\chi(d)$ is multiplicative: for coprime nonzero $m,n$,
--
--   $$
--   \sum_{d\mid mn}\chi(d)=\Bigl(\sum_{d\mid m}\chi(d)\Bigr)\Bigl(\sum_{d\mid n}\chi(d)\Bigr).
--   $$
--
--   **Formalization Note** Level `$N$` is arbitrary.
-- source:
--   CNF e8; multiplicative arithmetic functions; hexagon:2611.01108v1

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField Finset

namespace ClassNumberFormula

theorem sum_chi_multiplicative {N : ℕ} (χ : DirichletCharacter ℂ N)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, χ d) =
      (∑ d ∈ m.divisors, χ d) * (∑ d ∈ n.divisors, χ d) := by sorry

end ClassNumberFormula
