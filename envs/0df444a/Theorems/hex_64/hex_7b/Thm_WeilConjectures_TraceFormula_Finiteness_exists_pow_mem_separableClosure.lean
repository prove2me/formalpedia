-- Prove2me | Theorems.hex_64.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_pow_mem_separableClosure
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_pow_mem_separableClosure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:42.755241+00:00
-- url     : https://prove2.me/theorems/647b134a-b2da-51ba-a6fa-1b960fce3f5c
-- title:
--   In a finite extension, a fixed power of the exponential characteristic sends every element into the separable closure
-- statement:
--   Let $L/K$ be a finite field extension and $q$ the exponential characteristic of $K$. There is $n$ with $y^{q^n}$ separable over $K$ for every $y\in L$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IntermediateField

theorem WeilConjectures.TraceFormula.Finiteness.exists_pow_mem_separableClosure (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (q : ℕ) [ExpChar K q] :
    ∃ n : ℕ, ∀ y : L, y ^ q ^ n ∈ separableClosure K L := by sorry
