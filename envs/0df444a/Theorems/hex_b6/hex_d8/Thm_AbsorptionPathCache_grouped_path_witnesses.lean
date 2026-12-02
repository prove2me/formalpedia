-- Prove2me | Theorems.hex_b6.hex_d8.Thm_AbsorptionPathCache_grouped_path_witnesses
-- name    : AbsorptionPathCache.grouped_path_witnesses
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T13:18:06.675853+00:00
-- url     : https://prove2.me/theorems/b6d8cdac-ec57-54e8-9380-860e1939f848
-- title:
--   Absorption witnesses by assigned path-union caching
-- statement:
--   Consider a finite topologically numbered DAG of homogeneous AND gates or homogeneous OR gates over F₂, with variable or constant leaves and disjoint syntactic supports at every binary gate. Each of q requests supplies a directed path from a root r to a target p of nonempty support, and is assigned either to its root or to its target. For each selected endpoint v, let E_v be the set of graph edges in the union of the paths assigned to v, with root and target endpoint types kept distinct. The open claim is that one shared arithmetic DAG over the original node-polynomial inputs computes all requested factor witnesses and coefficients for the three outer Tseitin clause certificates, using at most 2·Σ_v |E_v|+1+q new constant, addition and multiplication nodes. Each witness h has total degree ≤n and satisfies r=p·h for an AND inner graph, or 1+r=(1+p)·h for an OR inner graph. For an AND inner graph, the outer gate is OR; for an OR inner graph, the outer gate is AND. In each case the three coefficient outputs form certificates linear in the Boolean-defect placeholder for p, vanish when the placeholder is zero, and substitute to the original three outer-clause falsification polynomials, each of degree ≤3n. Attaching the three placeholder multiplications per request adds at most 3q nodes. Input gate polynomials and valid request paths are supplied, and their construction or search cost is excluded. This is a path-union upper bound, not optimality, a general-CNF result, or an originality claim; the full proposition remains open.
-- source:
--   Research candidate events P06:382–385; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-30/P06v220261130T021945Z01-P06v220261130T021945Z01.jsonl line 1.

import Definitions.hex_54.hex_4b.Def_Def_AbsorptionPathCache

theorem AbsorptionPathCache.grouped_path_witnesses : AbsorptionPathCache.FullStatement := by sorry
