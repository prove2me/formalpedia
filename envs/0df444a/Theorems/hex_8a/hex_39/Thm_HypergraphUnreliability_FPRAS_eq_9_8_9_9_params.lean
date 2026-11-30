-- Prove2me | Theorems.hex_8a.hex_39.Thm_HypergraphUnreliability_FPRAS_eq_9_8_9_9_params
-- name    : HypergraphUnreliability.FPRAS.eq_9_8_9_9_params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:01:23.983037+00:00
-- url     : https://prove2.me/theorems/8a39058a-eecc-4e45-bb70-64136cd9b8cb
-- title:
--   (9.8)–(9.9): weighted sampler parameters, $h'R\le1$, Euler and fixed-bit errors $\le\varepsilon/(1024N)$
-- statement:
--   Equations (9.8)–(9.9) of §9.4: the parameters of the weighted sampler on the connected quotient.
--
--   Let $D$ be the regular connected quotient (§9.1): $n\ge2$ vertices, $m$ edge labels, failure probabilities $0<p_e<1$. Fix rational $\varepsilon\in(0,1)$ and any $\delta$. Let $r'_e$ be the rounded rates (9.2), $R=\sum_e r'_e$ (9.3), $N=\binom n2$, and set
--   $$M_0=\max\{1,R\},\qquad L'=\Big\lceil\frac{1024\,N M_0^2}{\varepsilon}\Big\rceil,\qquad h'=\frac1{L'}.$$
--   Let $q'\ge1$ be the least integer with
--   $$2^{q'}\ \ge\ \frac{1024\,N\,[N+L'(2m+2)]}{\varepsilon}.$$
--   Then:
--
--   1. the Euler probabilities are valid: $h'R\le1$;
--   2. the Euler error is small: $R^2/L'\le\varepsilon/(1024N)$;
--   3. $q'\ge1$ and $[N+L'(2m+2)]\,2^{-q'}\le\varepsilon/(1024N)$;
--   4. by Lemma 7.3, the law $\hat P$ of the pair and terminal state of one fixed-bit sample of the weighted sampler satisfies
--   $$d_{\mathrm{TV}}(\hat P,P)\le\frac{\varepsilon}{1024N},$$
--   where $P$ is the corresponding law with exact categorical draws.
--
--   These are the parameter facts behind the finite-sampling bound (9.10): the Euler error and the fixed-bit error are each at most $\varepsilon/(1024N)$.
--
--   **Formalization Note** The parameters are the fields `L`, `h`, `q` of `D.params ε δ`; $q'$ is `bitWidth` of the displayed bound.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §9.4, equations (9.8), (9.9) and the sentence following (9.9) (p. 14)

import Mathlib
import Definitions.hex_14.hex_bd.Def_HypergraphUnreliability_FPRAS_WeightedAlgorithm
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

open LabeledHypergraph

/-- (9.8)–(9.9), p. 14: the weighted sampler's parameters. With `M₀ = max{1,R}`, `L′ = ⌈1024 N M₀²/ε⌉`,
`h′ = 1/L′` and `q′` the least `q ≥ 1` with `2^q ≥ 1024 N [N + L′(2m+2)]/ε`: the Euler probabilities are
valid (`h′ R ≤ 1`), the Euler error `R²/L′` and the fixed-bit quantity `[N + L′(2m+2)] 2^{-q′}` are each
at most `ε/(1024 N)`, and (by Lemma 7.3) the fixed-bit sample law is within `ε/(1024 N)` of the
exact-draw law in total variation. -/
theorem eq_9_8_9_9_params (D : QuotientData) (hD : D.Regular) (ε δ : ℚ) (h0 : 0 < ε) (h1 : ε < 1) :
    (1 / (D.L' ε : ℚ)) * D.R ε ≤ 1 ∧
    (D.R ε) ^ 2 / (D.L' ε : ℚ) ≤ ε / (1024 * D.N) ∧
    1 ≤ (D.params ε δ).q ∧
    (D.N + (D.L' ε : ℚ) * (2 * D.m + 2)) * (1 / 2 : ℚ) ^ (D.params ε δ).q ≤ ε / (1024 * D.N) ∧
    tvDist (D.params ε δ).sampleLaw (D.params ε δ).exactSampleLaw ≤ ((ε / (1024 * D.N) : ℚ) : ℝ) := by
  sorry

end HypergraphUnreliability.FPRAS
