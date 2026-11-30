-- Prove2me | Theorems.hex_a3.hex_36.Thm_tight_worst_case_size_of_sparse_support_circuits
-- name    : tight_worst_case_size_of_sparse_support_circuits
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:40:19.207131+00:00
-- url     : https://prove2.me/theorems/a336f629-62d5-5b51-ac06-f0a4ab907124
-- title:
--   Tight worst-case circuit size for sparse Boolean supports
-- statement:
--   Let m and K be positive integers with K² ≤ 2^m. Among Boolean functions on m inputs whose accepting support has exactly K points, the worst-case size of a fan-in-at-most-two Boolean circuit is on the scale m + mK/log₂(m+K). In the integer formulation, let L = 1 + ⌊log₂(m+K)⌋ and A = m + ⌊mK/L⌋. Every such support has a circuit with at most 128A gate slots, and some such support cannot be realized by any circuit with at most ⌊A/128⌋ slots.
-- source:
--   Formalized research result, inventory entry P04-01.

import Definitions.hex_b5.hex_87.Def_B66P0401
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
open SparseSupportCircuit
open scoped BigOperators
open SparseSupportCircuit
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open SparseSupportCircuit

theorem tight_worst_case_size_of_sparse_support_circuits (m K : ℕ) (mp : 0<m) (kp : 0<K) (sparse : K^2≤2^m) : (∀ rows : Finset (Input m), rows.card=K → ∃ s≤128*sparseScale m K, ∃ C : CircuitCode m s, accepted C=rows) ∧ (∃ rows : Finset (Input m), rows.card=K ∧ ∀ s≤sparseScale m K/128, ∀ C : CircuitCode m s, accepted C≠rows) := by sorry
