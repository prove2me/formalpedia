-- Prove2me | Theorems.hex_db.hex_20.Thm_ProperEqExtensive_Sec5_planMixture_seqProperBR
-- name    : ProperEqExtensive.Sec5.planMixture_seqProperBR
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:53:36.620974+00:00
-- url     : https://prove2.me/theorems/db204226-6e9e-5d28-b994-045138c2cbc9
-- title:
--   Plan mixtures are $\epsilon$-sequentially proper best responses
-- statement:
--   A **plan-mixture** construction of $\epsilon$-sequentially proper best responses: mix one optimal pure plan per sequence, with geometric weights ordered by the values $u^*(\sigma)$.
--
--   Let $T$ be a tree-form decision problem with sequence set $\Sigma$, $|\Sigma|=d$, sequence-form polytope $X$, and pure plans $S\subset X$. Fix a utility vector $u\in\mathbb R^\Sigma$, and let $u^*(\sigma)=\max\{\langle x,u\rangle: x\in X,\ x[\sigma]=1\}$ be the value of LP (3). Consider the following data:
--
--   - for every sequence $\sigma$, a pure plan $b_\sigma\in S$ that plays to $\sigma$ ($b_\sigma[\sigma]=1$) and is optimal among such plans, $\langle b_\sigma,u\rangle=u^*(\sigma)$;
--   - a ranking $\pi:\Sigma\to\{0,\dots,d-1\}$ (a bijection) that is consistent with $u^*$: $u^*(\sigma)<u^*(\sigma')$ implies $\pi(\sigma')<\pi(\sigma)$.
--
--   **Claim.**
--
--   1. For every $0<\epsilon\le1$, with $\eta=\epsilon/2$, the strategy
--
--   $$
--   x_\epsilon=\frac{\sum_{\sigma\in\Sigma}\eta^{\pi(\sigma)}\,b_\sigma}{\sum_{\sigma\in\Sigma}\eta^{\pi(\sigma)}}
--   $$
--
--   is an $\epsilon$-sequentially proper best response to $u$: it lies in $X$, it is fully mixed, and $x_\epsilon[\sigma]\le\epsilon\,x_\epsilon[\sigma']$ whenever $u^*(\sigma)<u^*(\sigma')$.
--
--   2. Such plans $b_\sigma$ and such a ranking $\pi$ always exist.
--
--   Unlike the strategy of Lemma 4.1, which puts geometric mass on individual actions, $x_\epsilon$ is the image of a point of the normal-form permutahedron on the $d$ plans $b_\sigma$. Its expected utility $\sum_\sigma\eta^{\pi(\sigma)}u^*(\sigma)$, up to normalization, is maximized over rankings exactly by the $u^*$-consistent ones, by the rearrangement inequality. Hence symbolic best responses over these plan-mixture vertices are $\epsilon$-sequentially proper. This is the sequence-form ingredient needed to run the potential-game local search framework invoked in Theorem 5.7(3) on extensive-form games.
--
--   **Formalization Note** $u^*$ is `TFDP.ustar` and an $\epsilon$-sequentially proper best response is `TFDP.IsSeqProperBR` (fully mixed form, p. 10). The ranking is an equivalence `Fin d ≃ Fin d`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4 (LP (3), definition of epsilon-sequentially proper best response, p. 9-10) and proof of Theorem 5.7(3) (PDF p. 18); construction supplied here for the sequence-form instantiation of the Anagnostides et al. (arXiv:2511.03968) framework.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem planMixture_seqProperBR (T : TFDP) (u : Fin T.m → ℝ) :
    (∀ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ),
      (∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ) →
      (∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        T.IsSeqProperBR u ε
          (fun τ => (∑ σ, (ε / 2) ^ (π σ : ℕ) * b σ τ) / ∑ σ, (ε / 2) ^ (π σ : ℕ))) ∧
    ∃ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ),
      (∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ) ∧
      (∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ) := by sorry

end ProperEqExtensive.Sec5
