-- Prove2me | Theorems.hex_97.hex_be.Thm_InfoRelaxTS_Gap_posterior_mean_martingale
-- name    : InfoRelaxTS.Gap.posterior_mean_martingale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:05:08.257532+00:00
-- url     : https://prove2.me/theorems/97be9ac5-31e5-57da-8455-7144d9fb0b8e
-- title:
--   Posterior means form a martingale: $\mathbb E(\hat\mu_{a,n+m}\mid R_{a,0:n-1})=\hat\mu_{a,n}$
-- statement:
--   This is the martingale property of the posterior means used in step (a) of (161) in the proof of $W^{\mathrm{IRS.FH}}\ge W^{\mathrm{IRS.V\text{-}Zero}}$ (Theorem 2) of Min, Maglaras and Moallemi: $\mathbb E(\hat\mu_{k,T-1}\mid R_{k,1},\dots,R_{k,n})=\hat\mu_{k,n}$.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. Under the outcome law $\omega\sim\mathcal I(y)$, let $R_{a,0},R_{a,1},\dots$ be the rewards of arm $a$, and let $\hat\mu_{a,k}$ be the posterior predictive mean of arm $a$ after its first $k$ rewards, i.e. the predictive mean at the belief $(\xi_a+R_{a,0}+\dots+R_{a,k-1},\,\nu_a+k)$. Then for all $n,m\ge0$ and every bounded measurable $g:\mathbb R^n\to\mathbb R$,
--   $$
--   \mathbb E\big[g(R_{a,0},\dots,R_{a,n-1})\,\hat\mu_{a,n+m}\big]=\mathbb E\big[g(R_{a,0},\dots,R_{a,n-1})\,\hat\mu_{a,n}\big].
--   $$
--   Equivalently, $\mathbb E\big(\hat\mu_{a,n+m}\mid R_{a,0},\dots,R_{a,n-1}\big)=\hat\mu_{a,n}$: the sequence $(\hat\mu_{a,k})_{k\ge0}$ is a martingale with respect to the arm's own reward filtration.
--
--   This identity lets the proof of Theorem 2 replace the valuation $\hat\mu_{a,T-1}$ of a pull by the earlier posterior mean $\hat\mu_{a,n}$ through Corollary 2, one pull at a time.
--
--   **Formalization Note** The first $n$ rewards of arm $a$ are `fun i : Fin n => (ω a).2 i`. Boundedness of $g$ is stated as $|g|\le C$.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.3.2, proof of W^FH >= W^V-Zero, step (a) of eq. (161), p. 58

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem posterior_mean_martingale {K : ℕ} (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n m : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ v, |g v| ≤ C) :
    ∫ ω, g (fun i => (ω a).2 i) * muHat M y a (n + m) ω ∂(I M y) =
      ∫ ω, g (fun i => (ω a).2 i) * muHat M y a n ω ∂(I M y) := by sorry

end InfoRelaxTS.Gap
