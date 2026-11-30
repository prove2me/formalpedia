-- Prove2me | Theorems.hex_90.hex_94.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_exact_kernel
-- name    : DirectedGlobalMincut.Sampling.marginal_contraction_exact_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:22:02.899138+00:00
-- url     : https://prove2.me/theorems/9094d270-1e4f-5704-af95-87f030b87750
-- title:
--   Exact Marginal Contraction kernel: $\mathbb E_{\kappa(T)}[\mathbf 1_{T'}]=(\mathbf 1_T+x)/2$
-- statement:
--   Exact Marginal Contraction as a Markov kernel.
--
--   Let $G$ be a directed graph with root $r$, and let $x$ be a point of the arborescence polytope $\mathcal A_r$. Then there is a single Markov kernel $\kappa$ from edge sets to probability distributions on edge sets such that, for every spanning $r$-arborescence $T$,
--
--   1. $\kappa(T)$ is supported on spanning $r$-arborescences, and
--   2. the marginals are exactly the midpoint:
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]=\frac{\mathbf 1_T+x}{2}.$$
--
--   This is the exact form of Lemma 2.2 (Marginal Contraction) of the source, when $q=x$ lies in $\mathcal A_r$ itself, packaged as one transition rule that can be iterated. Iterating it $t$ times gives a Markov chain whose marginals equal $(1-2^{-t})x+2^{-t}\mathbf 1_{T_0}$ exactly.
--
--   **Formalization Note** Off arborescences the kernel is arbitrary. Probabilities are `PMF` values converted to reals.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (Marginal Contraction), p. 2, and Section 4.1 (exchange-based construction); exact-marginal form with x in A_r (equality E[1_{T'} | T] = (1_T + x)/2), stated as a single Markov kernel on edge sets; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem marginal_contraction_exact_kernel {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e = (incidence T e + x e) / 2) := by sorry

end DirectedGlobalMincut.Sampling
