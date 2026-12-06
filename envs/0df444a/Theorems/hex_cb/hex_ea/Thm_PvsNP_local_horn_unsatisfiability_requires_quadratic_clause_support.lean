-- Prove2me | Theorems.hex_cb.hex_ea.Thm_PvsNP_local_horn_unsatisfiability_requires_quadratic_clause_support
-- name    : PvsNP.local_horn_unsatisfiability_requires_quadratic_clause_support
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:19.772004+00:00
-- url     : https://prove2.me/theorems/cbeac27f-7c85-557d-bf19-640050b815f6
-- title:
--   Every explicit refutation support for a radius-one Horn tableau is quadratic
-- statement:
--   Consider a synchronous process on the integer line with a symbol alphabet, an initial row, and a local rule that reads the left, central, and right symbols. Use atoms $X_{t,i,a}$ for cell symbols and $Y_{t,i,a,b}$ for ordered pairs of symbols. Allow three kinds of positive ground clauses.
--
--   1. Initial facts for the given initial row.
--   2. Pair introductions $X_{t,i-1,a}\land X_{t,i,b}\to Y_{t,i,a,b}$.
--   3. Updates $Y_{t,i,a,b}\land X_{t,i+1,c}\to X_{t+1,i,F(a,b,c)}$, where $F$ is the local rule.
--
--   Let $S$, $R$, and $U$ be finite sets of clauses of these three kinds. If their union with the single negative unit $\neg X_{T,z,f}$ is unsatisfiable, then
--
--   $$
--   |S|+|R|+|U|\ge (T+1)^2+T^2.
--   $$
--
--   This bounds the number of input clauses in any explicit subset supporting the contradiction, independently of the choice of sound inference rules.
-- source:
--   Original calculation for the radius-one Horn template. General least-model background: Dowling and Gallier, Linear-time algorithms for testing the satisfiability of propositional Horn formulae (1984), pp. 268–271, https://doi.org/10.1016/0743-1066(84)90014-1.

import Mathlib

set_option autoImplicit false

theorem PvsNP.local_horn_unsatisfiability_requires_quadratic_clause_support {S : Type} [DecidableEq S]
    (rule : S → S → S → S) (initial : ℤ → S)
    (seeds : Finset ℤ) (reads : Finset (ℕ × ℤ × S × S))
    (updates : Finset (ℕ × ℤ × S × S × S)) (T : ℕ) (z : ℤ) (forbidden : S)
    (unsat : ¬ ∃ (cell : ℕ → ℤ → S → Prop) (pair : ℕ → ℤ → S → S → Prop),
      (∀ i ∈ seeds, cell 0 i (initial i)) ∧
      (∀ t i a b, (t,i,a,b) ∈ reads → cell t (i-1) a → cell t i b → pair t i a b) ∧
      (∀ t i a b c, (t,i,a,b,c) ∈ updates →
        pair t i a b → cell t (i+1) c → cell (t+1) i (rule a b c)) ∧
      ¬ cell T z forbidden) :
    (T+1)^2 + T^2 ≤ seeds.card + reads.card + updates.card := by sorry
