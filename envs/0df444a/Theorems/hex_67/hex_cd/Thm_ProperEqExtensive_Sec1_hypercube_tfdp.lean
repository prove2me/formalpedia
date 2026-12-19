-- Prove2me | Theorems.hex_67.hex_cd.Thm_ProperEqExtensive_Sec1_hypercube_tfdp
-- name    : ProperEqExtensive.Sec1.hypercube_tfdp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:16.471058+00:00
-- url     : https://prove2.me/theorems/67cd7d06-a7a5-5586-b19c-825cf000bde0
-- title:
--   The hypercube $[0,1]^d$ is the sequence-form polytope of a Bayesian decision problem
-- statement:
--   Extensive-form games contain the hypercube as a special case: $[0,1]^d$ is, up to an injective affine map that preserves linear utilities, the sequence-form strategy polytope of a Bayesian (one-shot) tree-form decision problem.
--
--   For every $d\in\mathbb N$ there is a tree-form decision problem $T$ with the following structure. The root observation point $\emptyset$ has $d$ child decision points $j_1,\dots,j_d$ (one per "type"), and each $j_i$ has exactly two actions, leading to the leaves $(i{:}1)$ and $(i{:}0)$. So $T$ has $2d+1$ sequences. There is also a map $L:\mathbb R^d\to\mathbb R^{2d+1}$,
--
--   $$
--   L(v)[\emptyset]=1,\qquad L(v)[(i{:}1)]=v_i,\qquad L(v)[(i{:}0)]=1-v_i,
--   $$
--
--   such that:
--
--   1. $L$ is affine and injective;
--   2. $L$ maps the cube $[0,1]^d$ **onto** the sequence-form polytope $X_T=\{x\ge0:\ x[\emptyset]=1,\ x[\emptyset]=x[(i{:}1)]+x[(i{:}0)]\ \forall i\}$;
--   3. the pure sequence-form strategies of $T$ are exactly the images $L(s)$ of the vertices $s\in\{0,1\}^d$;
--   4. linear utilities transfer: for every $u\in\mathbb R^d$ there is $U\in\mathbb R^{2d+1}$ with $\langle U,L(v)\rangle=\langle u,v\rangle$ for all $v$.
--
--   This is the reduction behind the claims in Section 1.1 that "extensive-form games ... contain the hypercube as a special case", and that the hardness of the Kohlberg–Mertens best response on the hypercube (Theorem 3.2) holds "even in Bayesian games" (Theorem 1.1).
--
--   **Formalization Note** The sequences are indexed by `Fin (d + d + 1)`: index $0$ is the root, then the $d$ sequences $(i{:}1)$, then the $d$ sequences $(i{:}0)$. The vertex $s\in\{0,1\}^d$ is written as `fun i => if b i then 1 else 0` for `b : Fin d → Bool`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1, p. 2 (PDF p. 4), 'Special case: the hypercube' and item 1 ('Extensive-form games, while containing the hypercube as a special case'), and Theorem 1.1 ('even in Bayesian games'); sequence-form constraints of Section 2.1, p. 6.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

theorem hypercube_tfdp (d : ℕ) :
    ∃ (T : TFDP) (L : (Fin d → ℝ) → (Fin T.m → ℝ)),
      T.m = 2 * d + 1 ∧ T.k = d ∧ (∀ j, T.parent j = T.root) ∧ (∀ j, (T.acts j).card = 2) ∧
      (∀ (v w : Fin d → ℝ) (t : ℝ), L (t • v + (1 - t) • w) = t • L v + (1 - t) • L w) ∧
      Function.Injective L ∧
      L '' {v | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} = T.seqPoly ∧
      (∀ y, y ∈ T.pure ↔ ∃ b : Fin d → Bool, L (fun i => if b i then 1 else 0) = y) ∧
      ∀ u : Fin d → ℝ, ∃ U : Fin T.m → ℝ, ∀ v, ip U (L v) = ip u v := by
  sorry

end ProperEqExtensive.Sec1
