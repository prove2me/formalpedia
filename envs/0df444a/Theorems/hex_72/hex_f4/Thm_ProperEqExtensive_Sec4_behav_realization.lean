-- Prove2me | Theorems.hex_72.hex_f4.Thm_ProperEqExtensive_Sec4_behav_realization
-- name    : ProperEqExtensive.Sec4.behav_realization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:24:56.763628+00:00
-- url     : https://prove2.me/theorems/72f49ac4-d22f-5ba9-bade-509bea9904ea
-- title:
--   The behavioral distribution (5) realizes $x$
-- statement:
--   Realization equivalence for the behavioral distribution of Equation (5).
--
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form polytope of a tree-form decision problem, with pure strategies $S$, the $0/1$ vertices of $X$. Let $x\in X$ be fully mixed, i.e. $x[\sigma]>0$ for every sequence $\sigma$. Define the behavioral distribution of $x$ (Equation (5) of the source)
--
--   $$
--   \lambda(s)=\prod_{ja\,:\,s[ja]=1}\beta_x(a\mid j),\qquad \beta_x(a\mid j)=\frac{x[ja]}{x[p_j]}.
--   $$
--
--   Then:
--   1. $\lambda(s)>0$ for every $s\in S$;
--   2. $\sum_{s\in S}\lambda(s)=1$, so $\lambda$ is a full-support probability distribution on $S$;
--   3. for every sequence $\sigma$, $\sum_{s\in S_\sigma}\lambda(s)=x[\sigma]$, where $S_\sigma=\{s\in S: s[\sigma]=1\}$;
--   4. $\mathbb E_{s\sim\lambda}\,s=x$.
--
--   This is the fact used in the proof of Theorem 4.2 and Lemma 4.3(1): "$\mathbb E_{s\sim\lambda}s[\sigma]=x^*[\sigma]$ by definition of the sequence form". It is the sequence-form version of Kuhn's realization equivalence between behavioral and mixed strategies.
--
--   **Formalization Note** $\lambda$ is `TFDP.behav x` of the platform definition `ProperEqExtensive_Mass`, defined on all of $\mathbb R^\Sigma$. Here $S$ is `TFDP.pure` and $S_\sigma$ is `TFDP.pureThrough σ`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 11 (PDF p. 13): Equation (5) and the proof of Lemma 4.3(1) ('E_{s~λ} s[σ] = x*[σ] by definition of the sequence form').

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem behav_realization (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (hp : ∀ σ, 0 < x σ) :
    (∀ s ∈ T.pure, 0 < T.behav x s) ∧ (∑ s ∈ T.pure, T.behav x s) = 1 ∧
      (∀ σ, ∑ s ∈ T.pureThrough σ, T.behav x s = x σ) ∧
      ∑ s ∈ T.pure, T.behav x s • s = x := by sorry

end ProperEqExtensive.Sec4
