-- Prove2me | Theorems.hex_b1.hex_85.Thm_NetworkEquilibriumCLS_LinearNash_encCut_inj
-- name    : NetworkEquilibriumCLS.LinearNash.encCut_inj
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:47.473663+00:00
-- url     : https://prove2.me/theorems/b1855c54-4d31-501c-91cd-b774323954c7
-- title:
--   The encoding of Max-Cut weight matrices is injective
-- statement:
--   The bit-string encoding `encCut` of weight matrices $w:\{0,\dots,n-1\}^2\to\mathbb N$ is injective: if $\mathrm{enc}(w)=\mathrm{enc}(w')$ for $w$ on $n$ vertices and $w'$ on $n'$ vertices, then $n=n'$ and $w=w'$.
--
--   The code consists of the self-delimiting binary code of $n$ followed by the self-delimiting list of rows, each row a self-delimiting list of naturals. Both can be parsed back uniquely. This is needed whenever the answers of `maxcutSearch` for an instance must be related to the matrix that produced it.
-- source:
--   Encoding conventions of the Local Max-Cut search problem `maxcutSearch` (Definitions NetworkEquilibriumCLS_LinearNash_LocalMaxCut), following Schäffer–Yannakakis, Simple local search problems that are hard to solve, SIAM J. Comput. 20 (1991)

import Mathlib
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

theorem NetworkEquilibriumCLS.LinearNash.encCut_inj {n n' : ℕ} (w : Fin n → Fin n → ℕ) (w' : Fin n' → Fin n' → ℕ)
    (h : NetworkEquilibriumCLS.LinearNash.encCut w = NetworkEquilibriumCLS.LinearNash.encCut w') :
    n = n' ∧ HEq w w' := by sorry
