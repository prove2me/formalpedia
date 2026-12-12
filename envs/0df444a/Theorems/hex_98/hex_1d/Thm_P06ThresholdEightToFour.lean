-- Prove2me | Theorems.hex_98.hex_1d.Thm_P06ThresholdEightToFour
-- name    : P06ThresholdEightToFour
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T04:31:46.808846+00:00
-- url     : https://prove2.me/theorems/981d192f-4610-5355-9af0-0f5b97c58bbd
-- title:
--   An exact drop from 8 to 4 in IPS source degree for a fixed double-threshold CNF over $\mathbb F_2$
-- statement:
--   Consider the eight-position contradiction with variables $x_i,u_i$ for $0\le i<8$. The original CNF $F$ forbids every four-element all-one subset of $x$ and every five-element all-one subset of $u$. It enforces $x_i+u_i=1$ by two actual binary clauses per position. This is the specified 16-variable, 142-clause table.
--
--   Let $G$ be the specified width-at-most-three recoding with 70 auxiliary AND variables and 416 clauses. The table fixes all guarded pair definitions, top clauses, binary XOR clauses and conditioned weakenings. The two encodings include Boolean generators for every variable, including auxiliary variables in $G$.
--
--   For a table $H$, let $D(H)$ denote the minimum ordinary total degree of a source polynomial $C(X,Y,Z)$ satisfying the formal identities
--
--   $$
--   C(X,0,0)=0,\qquad C(X,F_H(X),X^2+X)=1,
--   $$
--
--   where $F_H$ is the vector of clause-falsification polynomials over $\mathbb F_2$ and squaring is coordinatewise. All variables and placeholders have degree one before substitution, and products of placeholders are allowed. Then
--
--   $$
--   D(F)=8,\qquad D(G)=4.
--   $$
--
--   This compares exact minima for two fixed presentations, not for arbitrary extensions or all input widths.
-- source:
--   Fixed eight-position threshold IPS verification, 11 December 2026, “Results already kernel checked”, original and re-encoded bounds. Exact signed tables in P06ThresholdEight: FixedOriginalLower.clauses and FixedNumericLower.clauses. Frozen data SHA-256: 80e5d256aa36623662bfc2bf3613e9c47313afafec487a1d417b1a68eeb602b4.

import Definitions.hex_e7.hex_93.Def_P06ThresholdEight

theorem P06ThresholdEightToFour :
    P06.Tail.ExactMin P06.Tail.FixedOriginalLower.clauses 8 ∧
    P06.Tail.ExactMin P06.Tail.FixedNumericLower.clauses 4 := by sorry
