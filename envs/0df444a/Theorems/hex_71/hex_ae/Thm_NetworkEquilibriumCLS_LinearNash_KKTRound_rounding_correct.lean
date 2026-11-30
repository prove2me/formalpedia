-- Prove2me | Theorems.hex_71.hex_ae.Thm_NetworkEquilibriumCLS_LinearNash_KKTRound_rounding_correct
-- name    : NetworkEquilibriumCLS.LinearNash.KKTRound.rounding_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:49:44.809652+00:00
-- url     : https://prove2.me/theorems/71ae501a-ca36-59b6-9356-29a2626deaff
-- title:
--   KKT rounding: an $\varepsilon$-KKT point rounds to an exact KKT point
-- statement:
--   Correctness of the explicit KKT rounding procedure (the mathematical half of Lemma 2.2).
--
--   Let $m\ge 1$ and let $p$ be a box-constrained quadratic $p(z)=\tfrac12 z^\top Qz+c^\top z$ on $[0,1]^m$ with rational $Q$ (symmetric) and $c$. Let $N=|\mathrm{enc}(p)|$ be the bit length of its encoding and $\varepsilon=\varepsilon(N)=2^{-(a+3Na+1)}$ with $a=8(N+1)^2+1$ the tolerance `roundEps`. If $z\in\mathbb Q^m$ is an $\varepsilon$-KKT point of $p$, i.e. $z\in[0,1]^m$ and for every $i$, with $F(z)=Qz+c$,
--   $$z_i>0\Rightarrow F_i(z)\le\varepsilon,\qquad z_i<1\Rightarrow F_i(z)\ge-\varepsilon,$$
--   then the rounded vector $y=\mathrm{roundDecode}(p,z)$ (level selection, integer linear system of active constraints, Gauss–Jordan elimination) has exactly $m$ entries and is an exact KKT point of $p$:
--   $$y\in[0,1]^m,\qquad y_i>0\Rightarrow F_i(y)\le 0,\qquad y_i<1\Rightarrow F_i(y)\ge 0 .$$
--
--   Together with the polynomial-time bounds of the same procedure, this gives Lemma 2.2: from any $\varepsilon$-KKT point an exact KKT point can be recovered.
--
--   **Formalization Note** The point $z$ is a rational vector; $\varepsilon$-KKT and KKT are the platform predicates `ApproxQuadraticKKT` / `QuadraticKKT` evaluated on the real casts. The output list is read with `getD i 0`.
-- source:
--   Anagnostides, Panageas and Yan, STOC 2027 submission #653, Lemma 2.2 (p.6); Fearnley, Goldberg, Hollender and Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, arXiv:2311.13738v2, Appendix A, Lemma A.1 (p.45) — rounding of an approximate KKT point to an exact one, implemented by Definitions.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding

import Mathlib
import Definitions.hex_1f.hex_52.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding

namespace NetworkEquilibriumCLS.LinearNash.KKTRound
theorem rounding_correct : ∀ (m : ℕ), 0 < m → ∀ (p : Quadratic m) (z : Fin m → ℚ),
    ApproxQuadraticKKT p (roundEps (encQuadratic p) : ℝ) (fun i => (z i : ℝ)) →
    (roundDecode p (List.ofFn z)).length = m ∧
    QuadraticKKT p (fun i => ((roundDecode p (List.ofFn z)).getD i 0 : ℝ)) := by sorry
end NetworkEquilibriumCLS.LinearNash.KKTRound
