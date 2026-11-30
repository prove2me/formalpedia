-- Prove2me | Theorems.hex_87.hex_30.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_halves_excess
-- name    : DirectedGlobalMincut.Sampling.marginal_contraction_halves_excess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:06.593261+00:00
-- url     : https://prove2.me/theorems/87301eb2-3fda-5584-92c8-e75532a26ae9
-- title:
--   Each Marginal Contraction step halves the excess above $q$: $\varepsilon\mapsto\varepsilon/2$
-- statement:
--   Each Marginal Contraction step halves the excess of the inclusion probabilities above $q$.
--
--   Let $G$ be a directed graph with root $r$, let $q$ be a real vector on arcs, and let $\kappa$ be a Marginal Contraction kernel: for every spanning $r$-arborescence $T$, $\kappa(T)$ is a distribution on arborescences with
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le\frac{\mathbf 1_T+q}{2}.$$
--   Let $T$ be a random arborescence with law $\mu$ whose inclusion probabilities exceed $q$ by at most $\varepsilon$:
--   $$\Pr_\mu[e\in T]\le q(e)+\varepsilon(e)\quad\text{for all arcs }e .$$
--   Draw $T'\sim\kappa(T)$. Then $T'$ is again an arborescence, and
--   $$\Pr[e\in T']\le q(e)+\tfrac12\varepsilon(e)\quad\text{for all arcs }e .$$
--
--   This is the sentence after Lemma 2.2 of the source, "each update halves the excess of the inclusion probabilities above $q$", for an arbitrary (random) starting tree. Iterating from a fixed $T_0$, where the excess is at most $\mathbf 1_{T_0}$, gives the bound $\mathbb E[\mathbf 1_{T_t}]\le(1-2^{-t})q+2^{-t}\mathbf 1_{T_0}$ used in the proof of Theorem 1.1.
--
--   **Formalization Note** The law of $T'$ is the PMF `μ.bind κ`; probabilities are converted to reals.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, remark after Lemma 2.2, p. 2: 'Each update halves the excess of the inclusion probabilities above q'; formalized for an arbitrary random starting arborescence; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem marginal_contraction_halves_excess {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (μ : PMF (Finset (Fin m))) (hμ : ∀ T ∈ μ.support, IsTree G r T)
    (ε : Fin m → ℝ) (hμE : ∀ e, ∑ T, (μ T).toReal * incidence T e ≤ q e + ε e) :
    (∀ T ∈ (μ.bind κ).support, IsTree G r T) ∧
    ∀ e, ∑ T, ((μ.bind κ) T).toReal * incidence T e ≤ q e + ε e / 2 := by sorry

end DirectedGlobalMincut.Sampling
