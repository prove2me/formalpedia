-- Prove2me | Theorems.hex_b8.hex_b2.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel
-- name    : DirectedGlobalMincut.Sampling.marginal_contraction_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:22:48.070803+00:00
-- url     : https://prove2.me/theorems/b8b2835c-c30a-5ef1-b8d8-52d26420ec40
-- title:
--   Lemma 2.2 as a Markov kernel: $\mathbb E_{\kappa(T)}[\mathbf 1_{T'}]\le(\mathbf 1_T+q)/2$
-- statement:
--   Marginal Contraction as a Markov kernel.
--
--   Let $G$ be a directed graph with root $r$, and let $q\ge0$ dominate some point of the arborescence polytope $\mathcal A_r$. Then there is a single Markov kernel $\kappa$ from edge sets to probability distributions on edge sets such that, for every spanning $r$-arborescence $T$,
--
--   1. $\kappa(T)$ is supported on spanning $r$-arborescences, and
--   2. $\displaystyle\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le\frac{\mathbf 1_T+q}{2}$ coordinatewise.
--
--   This is Lemma 2.2 (Marginal Contraction) of the source, packaged as one transition rule that can be applied repeatedly. Its two properties are exactly the hypotheses of the iterated bound $\mathbb E[\mathbf 1_{T_t}]\le(1-2^{-t})q+2^{-t}\mathbf 1_{T_0}$ used in the proof of Theorem 1.1.
--
--   **Formalization Note** Off arborescences the kernel is arbitrary. Probabilities are `PMF` values converted to reals.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (Marginal Contraction), p. 2: 'Given an r-arborescence T and a nonnegative vector q dominating some x in A_r, ... outputs a random r-arborescence T' with E[1_{T'} | T] <= (1_T + q)/2'; stated as a single Markov kernel on edge sets, ready for the t-round iteration in the proof of Theorem 1.1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem marginal_contraction_kernel {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : Dominates G r q) :
    ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) := by sorry

end DirectedGlobalMincut.Sampling
