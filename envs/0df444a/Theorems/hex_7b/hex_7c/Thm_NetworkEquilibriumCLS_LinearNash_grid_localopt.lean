-- Prove2me | Theorems.hex_7b.hex_7c.Thm_NetworkEquilibriumCLS_LinearNash_grid_localopt
-- name    : NetworkEquilibriumCLS.LinearNash.grid_localopt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:16:43.716892+00:00
-- url     : https://prove2.me/theorems/7b7c65fe-6ef8-51d2-8ec0-7f8a9d19ee9e
-- title:
--   Grid local search yields $\epsilon$-KKT points (proof of Lemma 3.1)
-- statement:
--   This is the grid part of the proof of Lemma 3.1: for any polynomial-time computable tolerance, the discrete local search over a uniform grid yields $\epsilon$-KKT points.
--
--   Let $\epsilon$ be a map from instance codes to rationals that is computable in polynomial time. Then there are a polynomial-time instance map $f$ and a polynomial-time decoder $g$ with the following property. For every $m\ge1$ and every rational quadratic objective
--   $$p(z)=\tfrac12 z^{\mathsf T}Qz+c^{\mathsf T}z,\qquad z\in[0,1]^m,$$
--   with code $x=\langle p\rangle$ and $\epsilon(x)>0$:
--
--   1. $f(x)$ is a valid LocalOpt instance: two well-formed Boolean circuits $P,N:[2^n]\to[2^n]$ with the same number $n$ of inputs (potential and neighbour function);
--   2. for every LocalOpt solution $t$ of $f(x)$, i.e. every $n$-bit string with $P(N(v))\ge P(v)$ for the node $v$ named by $t$, the string $g(x\#t)$ encodes a rational point $z\in[0,1]^m$ that is an $\epsilon(x)$-KKT point of $p$:
--   $$z_i>0\ \Rightarrow\ \nabla_i p(z)\le\epsilon(x),\qquad z_i<1\ \Rightarrow\ \nabla_i p(z)\ge-\epsilon(x)\qquad(i\in[m]).$$
--
--   In the source construction the instance is the grid $\{0,1/M,\dots,1\}^m$ with $M=2^k-1$ and spacing $\delta=1/M$ small enough that $\delta\max(1,\max_i|Q_{ii}|)/2\le\epsilon$, each grid point is written with $m$ blocks of $k$ bits, two grid points are neighbours if they differ by $\pm\delta e_i$, the potential is the integer rescaling $2DM^2p(z)$ shifted to be nonnegative, and a local optimum $z$ satisfies $0\le p(z\pm\delta e_i)-p(z)=\pm\delta F_i(z)+\tfrac{\delta^2}{2}Q_{ii}$ whenever $z\pm\delta e_i$ is a grid point. Combined with the rounding Lemma 2.2 this gives Lemma 3.1.
--
--   **Formalization Note** Polynomial time is Cook's one-tape machine model (`CookPvsNP.PolyTimeComputable`); the decoder reads the tagged pair $x\#t$ (`pairCode`). The tolerance map is a parameter because Lemma 2.2 supplies it. The source assumes $|Q_{ii}|\le1$ after rescaling; here every symmetric rational $Q$ is allowed and the grid is refined by the factor $\max(1,\max_i|Q_{ii}|)$ instead.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), p.8-9 (PDF 9-10), proof of Lemma 3.1 (grid construction, the two one-sided difference inequalities, and the integer rescaling 2DM^2 p(z) to the standard PLS form)

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding
import Definitions.hex_11.hex_b0.Def_ConstrSOSP_LocalOpt

namespace NetworkEquilibriumCLS.LinearNash
theorem grid_localopt (epsilon : List Bool → ℚ) (hε : PolyTime (fun x => encRat (epsilon x))) :
    ∃ (f : List Bool → List Bool) (g : List (Option (Bool ⊕ Bool)) → List Bool),
      PolyTime f ∧ PolyTime g ∧
      ∀ (m : ℕ), 0 < m → ∀ p : Quadratic m, 0 < epsilon (encQuadratic p) →
        ConstrSOSP.LocalOpt.valid (f (encQuadratic p)) ∧
        ∀ t, ConstrSOSP.LocalOpt.answer (f (encQuadratic p)) t →
          approxAnswers p (epsilon (encQuadratic p)) (g (pairCode (encQuadratic p) t)) := by sorry

end NetworkEquilibriumCLS.LinearNash
