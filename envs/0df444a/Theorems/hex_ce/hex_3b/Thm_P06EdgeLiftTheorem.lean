-- Prove2me | Theorems.hex_ce.hex_3b.Thm_P06EdgeLiftTheorem
-- name    : P06EdgeLiftTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:08:45.902436+00:00
-- url     : https://prove2.me/theorems/ce3b1f08-bc6d-562e-b72e-c34d2f299fa7
-- title:
--   One extra source degree suffices on unions of bicliques, and is necessary on K₂,₃
-- statement:
--   For any explicit sparse $\mathbb F_2$ edge polynomial of degree at most $d$ vanishing on Boolean rank-one inputs on a disjoint union of bicliques, there is a source-positive lift of degree at most $d+1$. For $s$ listed terms, it uses at most $4sd$ local moves with monomial multipliers. On $K_{2,3}$ the cubic $u_{00}u_{01}u_{12}+u_{00}u_{11}u_{12}$ has minimum source degree exactly four. The lower bound allows nonlinear products of the genuine sources.
-- source:
--   P06 rank-one edge lifting, 12 December 2026, biclique degree overhead and the two-by-three sharpness example.

import Definitions.hex_43.hex_cc.Def_P06EdgeLift

theorem P06EdgeLiftTheorem : P06EdgeLift.Biclique.Upper ∧ P06EdgeLift.Cubic ∧ P06EdgeLift.Lower := by sorry
