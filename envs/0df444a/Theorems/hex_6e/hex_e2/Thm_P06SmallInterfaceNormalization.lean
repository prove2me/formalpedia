-- Prove2me | Theorems.hex_6e.hex_e2.Thm_P06SmallInterfaceNormalization
-- name    : P06SmallInterfaceNormalization
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:44:23.925596+00:00
-- url     : https://prove2.me/theorems/6ee2e861-07ce-5d96-9a6b-368e9dc7e616
-- title:
--   Shared source-linear certificates for multilinear normalization through a small Boolean interface
-- statement:
--   Let a truth-table module have $k$ distinct boundary wires, $n$ rows including inputs, fan-in at most $d$, and valid truth and level annotations, with positive gate levels strictly increasing along incoming edges. Suppose the supplied boundary Booleanity lifts have source degree at most $L\ge1$. There is a common source-linear straight-line computation using at most $n2^k(2k+3d+3)$ additional binary gates. For each wire $u$, at most $2^k$ more gates certify $X_u+P_u$ in the ordinary polynomial ring over $\mathbb F_2$, with source degree at most $L+k+1+(d+1)h(u)$. The interpolant $P_u$ agrees with the wire truth table, has degree at most one in each boundary variable and degree zero in all others. The cost excludes the supplied boundary lifts and counts references to already constructed values as free.
-- source:
--   Small-interface truth-table normalization, December 2026. The proof uses assignment-indexed mismatch sharing rather than expanding compositions of gate polynomials.

import Definitions.hex_c6.hex_82.Def_P06BooleanInterface

theorem P06SmallInterfaceNormalization : ∀ (k d L : Nat) (A : P06BooleanInterface.Table k) (h : Nat → Nat)
    (C : List (P06BooleanInterface.Row k)), 1 ≤ L → P06BooleanInterface.Valid A h d C →
    P06BooleanInterface.Normalizes A h d L C := by sorry
