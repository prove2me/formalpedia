-- Prove2me | Theorems.hex_d1.hex_7b.Thm_CollectiveTreeExploration_Async_Aux_fracMin_deriv
-- name    : CollectiveTreeExploration.Async.Aux.fracMin_deriv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:17.372015+00:00
-- url     : https://prove2.me/theorems/d17baf6b-01df-517e-9106-a30c19c389e1
-- title:
--   Derivative of the fractional minimizer under elongation of a leaf edge
-- statement:
--   Let $T$ be a tree of the continuous tree-mining game, $k\ge 2$, $\varepsilon=\log(4/3)/\log(2k)$, $p=1+\varepsilon$, and let $y=y(T)$ be the minimizer of the multiscale power regularizer $\Phi_T$. Fix a non-root leaf $l$ and regard the length $d_l$ of the edge $(p_l,l)$ as a variable $L$, all other lengths being fixed; write $y(L)$ and $\Phi(L)=\Phi_{T(L)}(y(L))$.
--
--   1. Every coordinate $L\mapsto y_v(L)$ is differentiable at $L=d_l$; write $\dot y_v$ for the derivative and $\dot y_u=\sum_{\ell\in L_u}\dot y_\ell$.
--   2. (Envelope identity) $\Phi$ is differentiable at $d_l$ with $\dot\Phi=y_l^{\,p}$.
--   3. $\dot y$ vanishes off the leaves and $\sum_{\ell\in L}\dot y_\ell=0$.
--   4. (Differentiated first-order condition) With $\rho_u=d_u y_u^{\varepsilon}$, for every leaf $\ell$,
--   $$\sum_{u\in\ell\to r}\varepsilon\,\frac{\rho_u}{y_u}\,\dot y_u+y_l^{\varepsilon}\,\mathbf 1\{\ell=l\}=\frac{y_l^{\,p}}{k}.$$
--
--   These are the analytic facts behind Lemma 3.1 (differentiability) and the first display of Lemma 3.6: they express that $\dot y$ is the current of the resistive network (8).
--
--   **Formalization Note** $\dot y_v$ is `ydot`, defined with `deriv`; item 1 asserts that this derivative exists.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, p.7 Lemma 3.1; p.9 chain rule display (Φ̇ = y_l^p) and Lemma 3.6, first display and its proof (p.10)

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer

namespace CollectiveTreeExploration.Async.Aux

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- Differentiability of the fractional minimizer in the length `d_l` of a leaf edge, with the
envelope identity `Φ̇ = y_l^p` (p.9) and the differentiated first-order condition (proof of
Lemma 3.6, p.10): for every leaf `ℓ`,
`∑_{u ∈ ℓ → r} ε (ρ_u / y_u) ẏ_u + y_l^ε 1{ℓ = l} = Φ̇ / k`.
Moreover `ẏ` vanishes off the leaves and has total leaf mass `0`. -/
theorem fracMin_deriv (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) :
    (∀ v : ℕ, HasDerivAt (fun L : ℝ => (T.setLen l L).fracMin k v) (T.ydot k l v) (T.len l)) ∧
    HasDerivAt (fun L : ℝ => (T.setLen l L).Phi k ((T.setLen l L).fracMin k))
      (T.fracMin k l ^ pexp k) (T.len l) ∧
    (∀ v : ℕ, v ∉ T.leaves → T.ydot k l v = 0) ∧
    ∑ ℓ ∈ T.leaves, T.ydot k l ℓ = 0 ∧
    (∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root,
        eps k * (T.rho k u / T.mass (T.fracMin k) u) * T.mass (T.ydot k l) u +
        (if ℓ = l then T.fracMin k l ^ eps k else 0) = T.fracMin k l ^ pexp k / k) := by sorry

end CollectiveTreeExploration.Async.Aux
