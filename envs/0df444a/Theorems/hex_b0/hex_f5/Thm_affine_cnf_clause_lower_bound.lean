-- Prove2me | Theorems.hex_b0.hex_f5.Thm_affine_cnf_clause_lower_bound
-- name    : affine_cnf_clause_lower_bound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:21:32.733796+00:00
-- url     : https://prove2.me/theorems/b0f53700-120a-534e-8d38-80be7bf89e93
-- title:
--   Exact CNF representations of affine Boolean relations require wide clauses
-- statement:
--   For a consistent binary affine system of row rank r, if each nonzero dual word has weight at least d, every nontautological clause in any exact representation on the same variables has width at least d, and the clause count is at least (1−2^(−r))2^d. For the matrix of all nonzero r-bit columns, n=2^r−1 and every nonzero dual word has weight exactly 2^(r−1).
-- source:
--   Formalized research result, inventory entry P06-08.

import Definitions.hex_af.hex_a5.Def_B66P0608
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open AffineClauseCount

theorem affine_cnf_clause_lower_bound {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (r : ℕ) (hr : 0<r) (A : (I → AffineClauseCount.K) →ₗ[AffineClauseCount.K] AffineClauseCount.V r) (sur : Function.Surjective A) (b : AffineClauseCount.V r) (C : J → AffineClauseCount.Clause I) (rep : AffineClauseCount.exactCNF A b C) (d : ℕ) (dist : ∀ L : AffineClauseCount.V r →ₗ[AffineClauseCount.K] AffineClauseCount.K, L ≠ 0 → d≤AffineClauseCount.rowWeight A L) : ((∀ j, d≤(C j).scope.card) ∧ 2^d*(2^r-1)≤Fintype.card J*2^r) ∧ (Fintype.card (AffineClauseCount.NZ r)=2^r-1 ∧ Function.Surjective (AffineClauseCount.simplex r) ∧ (∀ L : AffineClauseCount.V r →ₗ[AffineClauseCount.K] AffineClauseCount.K, L≠0 → AffineClauseCount.rowWeight (AffineClauseCount.simplex r) L=2^(r-1)) ∧ ∀ (C' : J → AffineClauseCount.Clause (AffineClauseCount.NZ r)), AffineClauseCount.exactCNF (AffineClauseCount.simplex r) b C' → 2^(2^(r-1))*(2^r-1)≤Fintype.card J*2^r) := by sorry
