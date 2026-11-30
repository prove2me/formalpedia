-- Prove2me | Theorems.hex_91.hex_53.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction_rate
-- name    : DirectedGlobalMincut.Sampling.iterated_marginal_contraction_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:23:15.689426+00:00
-- url     : https://prove2.me/theorems/91532b94-2330-593a-8f94-e2f854d340ca
-- title:
--   Iterated marginal contraction at rate $\alpha$: $\mathbb E[\mathbf 1_{T_t}]\le(1-(1-\alpha)^t)q+(1-\alpha)^t\mathbf 1_{T_0}$
-- statement:
--   Iterated marginal contraction with an arbitrary mixing rate.
--
--   Let $\alpha\le1$, and let $\kappa$ be a Markov kernel on edge sets of $G$. Suppose $\kappa$ maps every spanning $r$-arborescence $T$ to a distribution on spanning $r$-arborescences with
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le(1-\alpha)\,\mathbf 1_T+\alpha\,q .$$
--   Run the chain from an arborescence $T_0$ for $t$ steps. Then every state is an arborescence and, for every arc $e$,
--   $$\mathbb E[\mathbf 1_{T_t}(e)]\le\big(1-(1-\alpha)^t\big)\,q_e+(1-\alpha)^t\,\mathbf 1_{T_0}(e).$$
--
--   Lemma 2.2 of the source is the case $\alpha=\tfrac12$, where the bound becomes $(1-2^{-t})q+2^{-t}\mathbf 1_{T_0}$. The general form shows that any contraction step with a constant rate $\alpha>0$ needs only $t=O(\log n/\alpha)$ rounds to make the $T_0$-term negligible on every cut. Such a step could come from a different support-mixing flow or a lazy version of Algorithm 1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (Marginal Contraction, factor 1/2) and its iteration in the proof of Theorem 1.1, p. 2-3: 'E[1_{T_t}] <= (1-2^{-t}) q + 2^{-t} 1_{T_0}'; generalized to an arbitrary mixing rate alpha <= 1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem iterated_marginal_contraction_rate {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (α : ℝ) (hα1 : α ≤ 1)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (1 - α) * incidence T e + α * q e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    (∀ T ∈ ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)).support, IsTree G r T) ∧
    (∀ e, ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e ≤
      (1 - (1 - α) ^ t) * q e + (1 - α) ^ t * incidence T₀ e) := by sorry

end DirectedGlobalMincut.Sampling
