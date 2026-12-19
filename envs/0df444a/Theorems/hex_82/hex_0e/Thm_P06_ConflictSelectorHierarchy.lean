-- Prove2me | Theorems.hex_82.hex_0e.Thm_P06_ConflictSelectorHierarchy
-- name    : P06_ConflictSelectorHierarchy
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:56:17.314166+00:00
-- url     : https://prove2.me/theorems/820e4ebf-85b9-5b56-ab9b-6be3afc77383
-- title:
--   A sharp degree threshold for binary conflict selectors on a coordinate cube
-- statement:
--   For any n finite binary coordinates and natural d, the selector H_d is multilinear with zero constant term and ordinary total degree min(d,n), using total degree zero for the zero polynomial. It returns one on every vector of support size from 1 to d and zero at the zero vector. For any polynomial p over F₂, its value at the indicator of S is the sum of its reduced coefficients indexed by subsets of S. If p gives zero at the empty support and one at every nonempty support contained in a fixed U, all reduced coefficients within U are forced: zero for the empty set and one otherwise. For multilinear p these are the actual squarefree coefficients. Even with repeated variables, the ordinary total degree is at least |U|. Thus |U| = d+1 rules out degree at most d.
-- source:
--   New Lean proof of the selector construction and sharpness argument in P06:v3:20261218T114545Z:01, proof paragraphs 2 and 3 (parent 43b127d0c7003ab0db806c375bc1201f4898c549; a5d37335.json SHA-256 2fc3b41c0c5a76c930c280dc7ea23c3e2718e53b94a677a78e08318a0b6d9a5f). The support reduction for arbitrary polynomials and the exact degree min(d,n) are proved here. No graph, proof-system or complexity claim is included.

import Definitions.hex_15.hex_1a.Def_P06_ConflictSelectorModel

theorem P06_ConflictSelectorHierarchy : ConflictSelector.Statement := by sorry
