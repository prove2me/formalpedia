-- Prove2me | Theorems.hex_4b.hex_f0.Thm_ClassNumberFormula_exists_nat_kroneckerSymbol_eq_neg_one
-- name    : ClassNumberFormula.exists_nat_kroneckerSymbol_eq_neg_one
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-28T09:56:38.944314+00:00
-- url     : https://prove2.me/theorems/4bf0658f-8043-50f7-b7fb-013ee5b724c6
-- title:
--   Kronecker symbols of absolute value $>2$ take the value $-1$
-- statement:
--   Let $d$ be an integer with $|d|>2$, and let $\chi$ be a Dirichlet character modulo $|d|$ that agrees with the Kronecker symbol: $\chi(n)=\bigl(\frac{d}{n}\bigr)$ for every natural number $n$. Then there exists $n$ such that
--
--   $$
--   \chi(n)=-1.
--   $$
--
--   When $d$ is a fundamental discriminant this is the standard fact that the Kronecker character is nonprincipal (its conductor is $|d|>1$). The hypothesis $|d|>2$ excludes the units $\pm1$ and the empty case $|d|=2$, which never arise as discriminants of quadratic fields by Hermite–Minkowski.
--
--   **Formalization Note** The statement is packaged over an arbitrary integer $d$ with $|d|>2$ so that the number-field packaging (discriminant of a degree-$2$ field) can be discharged by Mathlib's `abs_discr_gt_two` alone.
-- source:
--   Mission 'Class Number Formula' (cc969585); Davenport GTM74 Ch.6; Wikipedia Class number formula rev 1366411311; hexagon:2611.01108v1

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem exists_nat_kroneckerSymbol_eq_neg_one (d : ℤ) (hd : 2 < |d|)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    ∃ n : ℕ, χ n = -1 := by sorry

end ClassNumberFormula
