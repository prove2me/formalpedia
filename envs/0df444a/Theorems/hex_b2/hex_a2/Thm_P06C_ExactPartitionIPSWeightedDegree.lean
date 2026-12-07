-- Prove2me | Theorems.hex_b2.hex_a2.Thm_P06C_ExactPartitionIPSWeightedDegree
-- name    : P06C_ExactPartitionIPSWeightedDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T16:30:41.463805+00:00
-- url     : https://prove2.me/theorems/b2a28b25-2a87-5270-a278-6a9090cdc717
-- title:
--   Exact weighted and unweighted IPS source degrees for exact violation partitions
-- statement:
--   For any field and any finite indexed family of non-tautological CNF clauses with no repeated literals, assume every Boolean assignment violates exactly one clause. Use the standard polynomial IPS source ring: inputs map to X_i; a clause source y_j maps to its formal violation indicator f_j(X); each Boolean-axiom source maps to X_i²−X_i; and the zero-source substitution keeps inputs X_i and sends all clause and Boolean-axiom sources to zero. A certificate satisfies these two polynomial identities before evaluation. Give input sources weight 1, clause sources weight deg(f_j), and Boolean-axiom sources weight 2. If w is the maximum clause width, the minimum weighted source degree is exactly w, while the minimum ordinary total degree is exactly 1. The formal result also proves deg(f_j) equals the clause width for every clause in this encoding.
-- source:
--   P06-C research event P06:v3:20261206T131945Z:01, with the standard IPS source-ring semantics verified independently.

import Definitions.hex_00.hex_64.Def_P06C_ExactViolationPartitionIPS

theorem P06C_ExactPartitionIPSWeightedDegree {n : ℕ} {J K : Type} [Field K] [Fintype J] (clauses : J → Finset (Fin n × Bool)) (hform : ∀ j, P06C.wellFormed (clauses j)) (hpart : P06C.exactViolationPartition clauses) (w : ℕ) (hwidth : ∀ j, P06C.clauseWidth (clauses j) ≤ w) (hattained : ∃ j, P06C.clauseWidth (clauses j) = w) : ((∃ c : MvPolynomial (P06C.Var n J) K, P06C.isStandardCertificate clauses c ∧ P06C.weightedSourceDegree (fun j => (P06C.clauseIndicator (K := K) (clauses j)).totalDegree) c ≤ w) ∧ ∀ c : MvPolynomial (P06C.Var n J) K, P06C.isStandardCertificate clauses c → w ≤ P06C.weightedSourceDegree (fun j => (P06C.clauseIndicator (K := K) (clauses j)).totalDegree) c) ∧ ((∃ c : MvPolynomial (P06C.Var n J) K, P06C.isStandardCertificate clauses c ∧ c.totalDegree ≤ 1) ∧ ∀ c : MvPolynomial (P06C.Var n J) K, P06C.isStandardCertificate clauses c → 1 ≤ c.totalDegree) ∧ (∀ j, (P06C.clauseIndicator (K := K) (clauses j)).totalDegree = P06C.clauseWidth (clauses j)) := by sorry
