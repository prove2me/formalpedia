-- Prove2me | Theorems.hex_8e.hex_0a.Thm_NetworkEquilibriumCLS_LinearNash_bilinear_checkable
-- name    : NetworkEquilibriumCLS.LinearNash.bilinear_checkable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:09:13.993211+00:00
-- url     : https://prove2.me/theorems/8e0af877-557d-4483-b6e3-cb751ed4da49
-- title:
--   Polynomial-time verification of exact Bilinear-KKT solutions
-- statement:
--   For every exponent $k\in\mathbb N$, the checking relation of the length-bounded Bilinear-KKT problem is decidable in polynomial time:
--
--   $$\{\,x\#y:\ x\ \text{encodes a rational quadratic } p(z)=\tfrac12z^\top Qz+c^\top z \text{ on }[0,1]^m,\ m\ge1,\ Q_{ii}=0,\ y \text{ encodes an exact KKT point } z\in\mathbb Q^m \text{ of } p,\ |y|\le(|x|+1)^k+k\,\}\in\mathrm P.$$
--
--   Here $z$ is an exact KKT point when $z\in[0,1]^m$ and, with $F=Qz+c$, for every $i$ we have $z_i>0\Rightarrow F_i(z)\le0$ and $z_i<1\Rightarrow F_i(z)\ge0$. The check parses $p$ and $z$, tests that every diagonal entry of $Q$ is zero, tests $z\in[0,1]^m$, evaluates the gradient in exact rational arithmetic and compares signs.
--
--   This is the verification clause of TFNP membership in Main Theorem 3.
--
--   **Formalization Note** The language is over `Option (Bool ⊕ Bool)` (Cook's checking-relation language with separator `none`), and $\mathrm P$ uses Cook's one-tape machines.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Main Theorem 3 (p.2), membership (verification clause), and §1.1 definition of Bilinear-KKT

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem bilinear_checkable (k : ℕ) :
    CookPvsNP.checkLang (fun x y => (bounded bilinearSearch k).valid x ∧
      (bounded bilinearSearch k).answer x y) ∈ CookPvsNP.P (Option (Bool ⊕ Bool)) := by sorry

end NetworkEquilibriumCLS.LinearNash
