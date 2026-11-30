-- Prove2me | Theorems.hex_7c.hex_69.Thm_ClassNumberFormula_not_factorsThrough_proper_of_fundamental_kronecker
-- name    : ClassNumberFormula.not_factorsThrough_proper_of_fundamental_kronecker
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T14:06:39.94939+00:00
-- url     : https://prove2.me/theorems/7c69fa22-bf81-5dae-9ec9-5f2e1800d2e4
-- title:
--   Fundamental Kronecker character does not factor through a proper divisor
-- statement:
--   Let $d$ be a fundamental discriminant with $|d|>2$ and $\chi$ the associated Kronecker character modulo $|d|$. Then $\chi$ does not factor through any proper divisor $m$ of $|d|$:
--
--   $$
--   m\mid |d|\ \text{and}\ m<|d| \implies \chi\text{ does not factor through }m.
--   $$
--
--   This is the arithmetic content of primitivity: a proper modulus would contradict fundamentality of $d$.
--
--   **Formalization Note** Uses Mathlib `DirichletCharacter.FactorsThrough`. Combined with `conductor = sInf` of the factoring moduli and `conductor_dvd_level`, this yields `conductor χ = |d|`.
-- source:
--   CNF e10; hexagon:2611.01108v1; Mathlib IsPrimitive/conductor; WORMHOLE conductor leaf

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField DirichletCharacter

namespace ClassNumberFormula

theorem not_factorsThrough_proper_of_fundamental_kronecker (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ))
    (m : ℕ) (hm : m ∣ d.natAbs) (hm_lt : m < d.natAbs) :
    ¬ DirichletCharacter.FactorsThrough χ m := by sorry

end ClassNumberFormula
