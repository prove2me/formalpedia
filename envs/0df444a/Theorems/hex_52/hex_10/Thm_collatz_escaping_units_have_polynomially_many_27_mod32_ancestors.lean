-- Prove2me | Theorems.hex_52.hex_10.Thm_collatz_escaping_units_have_polynomially_many_27_mod32_ancestors
-- name    : collatz_escaping_units_have_polynomially_many_27_mod32_ancestors
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:06:51.150308+00:00
-- url     : https://prove2.me/theorems/52102716-e968-5202-b3cf-ae3caac28afd
-- title:
--   Polynomial abundance of 27 mod 32 ancestors of any escaping unit
-- statement:
--   For a positive escaping unit $y$ and every $X\ge y$, at least $(475/10000)(X/y)^{3/4}$ distinct starts $x\equiv27\pmod{32}$ of size at most $2^{53}X$ eventually reach $y$ and therefore escape.
-- source:
--   Combines https://prove2.me/theorems/234f97b4-687c-5bde-8277-1127f87f0dbb with https://prove2.me/theorems/7548b1a4-68e1-5042-b77f-dcfcc0682e90.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

theorem collatz_escaping_units_have_polynomially_many_27_mod32_ancestors (y X : ℕ) (hy : 0 < y) (hyX : y ≤ X) (hunit : y%3≠0)
    (hescape : ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u≤t → H < collatzStep^[t] y) :
    ∃ A : Finset ℕ,
      (475:ℝ)*(X:ℝ)^(3/4:ℝ) ≤ 10000*(A.card:ℝ)*(y:ℝ)^(3/4:ℝ) ∧
      ∀ x ∈ A, x%32=27 ∧ x≤2^53*X ∧
        (∃ t : ℕ, collatzStep^[t] x=y) ∧
        (∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u≤t → H < collatzStep^[t] x) := by sorry
