-- Prove2me | Theorems.hex_cf.hex_47.Thm_WeilConjectures_ArtinApprox_ChainRule_linearIndependent_jacobian_inr
-- name    : WeilConjectures.ArtinApprox.ChainRule.linearIndependent_jacobian_inr
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:36.839847+00:00
-- url     : https://prove2.me/theorems/cf47f40b-d391-5489-b283-d539073110d7
-- title:
--   Linear independence of the $y$-part of the jacobian
-- statement:
--   Let $\hat y\in K[[x]]^\tau$ and $f_1,\dots,f_h\in K[x\sqcup y]$ with $f_i(x,\hat y)=0$, and assume some $h\times h$ minor of the jacobian (columns among all variables) is nonzero at $(x,\hat y)$. Then the rows $(\partial f_i/\partial y_k(x,\hat y))_k$, $i=1,\dots,h$, are linearly independent over $\operatorname{Frac}K[[x]]$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.9 and the reductions (5.6)–(5.9), pp. 46–47 (Numdam PDF pp. 25–26). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_20.Def_WeilConjectures_ArtinApprox_ChainRule

open MvPolynomial
variable {K : Type*} [Field K] {σ τ : Type*} [Fintype σ] [Fintype τ]
attribute [local instance] WeilConjectures.ArtinApprox.ChainRule.isDomain_mvPowerSeries

theorem WeilConjectures.ArtinApprox.ChainRule.linearIndependent_jacobian_inr (ŷ : τ → MvPowerSeries σ K) {h : ℕ}
    (f : Fin h → MvPolynomial (σ ⊕ τ) K)
    (hf : ∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0) (e : Fin h → σ ⊕ τ)
    (he : aeval (Sum.elim MvPowerSeries.X ŷ) (Matrix.of fun i j ↦ pderiv (e j) (f i)).det ≠ 0) :
    LinearIndependent (FractionRing (MvPowerSeries σ K)) fun i k ↦
      algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))
        (aeval (Sum.elim MvPowerSeries.X ŷ) (pderiv (Sum.inr k) (f i))) := by sorry
