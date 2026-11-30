-- Prove2me | Theorems.hex_98.hex_5c.Thm_NetworkEquilibriumCLS_LinearNash_normalizeQ_kkt
-- name    : NetworkEquilibriumCLS.LinearNash.normalizeQ_kkt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:22:35.395966+00:00
-- url     : https://prove2.me/theorems/985cd1dd-e7c7-4546-817c-8d6585b72bd0
-- title:
--   Diagonal normalization preserves exact KKT points
-- statement:
--   Let $p(z)=\tfrac12z^\top Qz+c^\top z$ be a rational quadratic on $[0,1]^m$, let $\lambda=\max(1,\max_i|Q_{ii}|)$ and $p'=p/\lambda$. Then
--
--   1. $|Q'_{ii}|=|Q_{ii}|/\lambda\le1$ for every $i$;
--   2. for every $z\in\mathbb R^m$, $z$ is an exact KKT point of $p'$ on $[0,1]^m$ if and only if it is an exact KKT point of $p$.
--
--   This is the normalization step "since positive rescaling preserves exact KKT points, we assume $|Q_{ii}|\le1$" used before the construction of Section 4.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.1 (p.6), paragraph after Definition 2.1

import Mathlib
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace NetworkEquilibriumCLS.LinearNash

theorem normalizeQ_kkt : ∀ (m : ℕ) (p : Quadratic m),
    IsNormalized (normalizeQ p) ∧ ∀ z : Fin m → ℝ, (QuadraticKKT (normalizeQ p) z ↔ QuadraticKKT p z) := by sorry

end NetworkEquilibriumCLS.LinearNash
