-- Prove2me | Theorems.hex_4d.hex_2e.Thm_HypergraphUnreliability_FPRAS_lemma_7_3_one_sample
-- name    : HypergraphUnreliability.FPRAS.lemma_7_3_one_sample
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:58:52.113916+00:00
-- url     : https://prove2.me/theorems/4d2e892f-3001-47d0-9980-790b45f2c03a
-- title:
--   Lemma 7.3 (one sample): fixed-bit sample within $[N+L(2m+2)]2^{-q}$ in TV
-- statement:
--   Lemma 7.3 (second part): the error of one fixed-bit sample, for general sampler parameters.
--
--   Let $H$ be a standing hypergraph on $n\ge2$ vertices with $m$ edge labels and positive rational rates $r_e$. Let $\Lambda=\min_{\emptyset\ne S\subsetneq V}\sum_{e\in\partial S}r_e$ be its minimum cut, and let $h\ge0$ with $h\sum_e r_e\le1$, $L\ge0$ and $q\ge1$. One sample of the sampler of §7.4 reads $q$ fair bits to draw a protected pair $w$ (uniform over the $N=\binom n2$ pairs, up to the fixed-bit error). It then performs $L$ Euler updates of the absorbing process $R_w$, each from $q$ fresh fair bits. An update from a live state $x$ chooses among at most $2m+2$ categories: each safe copy of $e$ with probability $h\,r_e/2$, the cemetery with probability $h(\kappa_w(x)-\Lambda)$, and staying put with the residual probability.
--
--   Let $\hat P$ be the law of the pair and terminal state produced by the bits, and let $P$ be the law obtained with exact categorical draws: a uniform pair followed by $L$ exact Euler steps. Then
--
--   $$d_{\mathrm{TV}}(\hat P,P)\ \le\ \big[N+L(2m+2)\big]\,2^{-q}.$$
--
--   This is the bound of Lemma 7.3 that specializes to (7.5) for the common-probability algorithm and to (9.9) for the weighted algorithm. Together with the Euler error of Lemma 7.2 it controls the bias of one implemented sample.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §7.3, Lemma 7.3 (p. 10), second sentence ('The error over the initial pair and at most L updates ...'), for general parameters as used in (7.5) and (9.9).

import Mathlib
import Definitions.hex_72.hex_34.Def_HypergraphUnreliability_FPRAS_EulerSampler
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

open LabeledHypergraph

theorem lemma_7_3_one_sample {n m : ℕ} (P : SamplerParams n m) (hH : P.H.Standing)
    (hr : ∀ e, 0 < P.r e) (hΛ : P.Λ = P.H.minCut P.r) (hh : 0 ≤ P.h)
    (hsum : P.h * ∑ e, P.r e ≤ 1) (hq : 1 ≤ P.q) :
    tvDist P.sampleLaw P.exactSampleLaw ≤
      (((n.choose 2 : ℕ) : ℝ) + (P.L : ℝ) * (2 * (m : ℝ) + 2)) * (1 / 2 : ℝ) ^ P.q := by sorry

end HypergraphUnreliability.FPRAS
