-- Prove2me | Theorems.hex_d1.hex_10.Thm_MLLangevin_ConvexA2_brownian_grid_increments_iid
-- name    : MLLangevin.ConvexA2.brownian_grid_increments_iid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:55:22.515943+00:00
-- url     : https://prove2.me/theorems/d1107d18-46fa-5b76-916d-b7ce23d6c9a9
-- title:
--   Brownian grid increments are i.i.d. $\mathcal N(0,hI_d)$
-- statement:
--   Let $W=(W_t)_{t\ge0}$ be a standard $d$-dimensional Brownian motion on a probability space $(\Omega,\mathcal F,\mathbb P)$ (independent real Brownian coordinates with continuous paths), and let $h>0$. Consider the increments of $W$ along the grid $h\mathbb N$,
--
--   $$\xi_k=W_{(k+1)h}-W_{kh},\qquad k\in\mathbb N .$$
--
--   Then the sequence $(\xi_k)_{k\ge0}$ is i.i.d. with common law $\mathcal N(0,hI_d)$: the law of $(\xi_k)_{k\in\mathbb N}$ on $(\mathbb R^d)^{\mathbb N}$ is the infinite product measure
--
--   $$\mathbb P\circ(\xi_k)_{k}^{-1}=\bigotimes_{k\in\mathbb N}\mathcal N(0,hI_d).$$
--
--   This is the probabilistic input behind every computation on the Euler scheme $\bar X^{\gamma}$ with constant step $h=\gamma$ in Egéa–Panloup: "the Brownian motion has centered and independent increments" (proof of Lemma 5.1(i)) and the Markov property of the scheme used in Lemma 3.2 and Proposition 5.1. It allows one to transfer any functional of the Euler scheme at grid times to the canonical space of i.i.d. Gaussian sequences.
--
--   **Formalization Note** $\mathcal N(0,hI_d)$ is written as the image of $\bigotimes_{i<d}\mathcal N(0,h)$ (Mathlib's `gaussianReal 0 h`) under `WithLp.toLp 2`, and the grid times are `((k : ℝ) * h).toNNReal`, exactly as in the definition of `eulerChain`.
-- source:
--   Egéa–Panloup, arXiv:2109.07753v2, p. 29 (proof of Lemma 5.1(i): "the Brownian motion has centered and independent increments") and p. 24 (Markov property in the proof of Lemma 3.2); standard property of Brownian motion.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open EthierKurtz

namespace MLLangevin.ConvexA2

theorem brownian_grid_increments_iid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → SDEState d) (hW : IsStandardBrownian P W)
    (h : ℝ) (hh : 0 < h) :
    P.map (fun ω (k : ℕ) => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω)
      = Measure.infinitePi (fun _ : ℕ =>
          (Measure.pi (fun _ : Fin d => gaussianReal 0 h.toNNReal)).map (WithLp.toLp 2)) := by sorry

end MLLangevin.ConvexA2
