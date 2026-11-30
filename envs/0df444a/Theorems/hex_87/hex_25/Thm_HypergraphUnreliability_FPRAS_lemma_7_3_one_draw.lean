-- Prove2me | Theorems.hex_87.hex_25.Thm_HypergraphUnreliability_FPRAS_lemma_7_3_one_draw
-- name    : HypergraphUnreliability.FPRAS.lemma_7_3_one_draw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:13:33.204146+00:00
-- url     : https://prove2.me/theorems/872542dc-7286-51f5-858b-a52ff66faeee
-- title:
--   Lemma 7.3 (one draw): fixed-bit categorical draw has TV error $\le C2^{-q}$
-- statement:
--   Lemma 7.3 (first part): the error of one fixed-bit categorical draw.
--
--   Let $(p_1,a_1),\dots,(p_k,a_k)$ be a finite list of categories with masses $p_i\ge0$, $\sum_i p_i=1$ and $k\le C$, and let $d$ be a default category. Draw $q$ fair bits, read them as a binary number $J\in\{0,\dots,2^q-1\}$, and return the first category $a_i$ whose half-open cumulative interval $[p_1+\dots+p_{i-1},\ p_1+\dots+p_i)$ contains $J/2^q$, or $d$ if there is none. Write $\hat P$ for the law of the returned category and $P(y)=\sum_{i:\,a_i=y}p_i$ for the exact categorical law. Then
--
--   $$d_{\mathrm{TV}}(\hat P,P)\ =\ \frac12\sum_y\big|\hat P(y)-P(y)\big|\ \le\ C\,2^{-q}.$$
--
--   This is the per-draw bound of §7.3 used to compare the fixed-bit sampler with the exact-draw sampler. Summed over the initial pair draw and at most $L$ updates, it gives the bound $[N+L(2m+2)]2^{-q}$ of Lemma 7.3.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §7.3, Lemma 7.3 (p. 10), first sentence: 'For a distribution with at most C categories, this draw has total variation error at most C2^{-q}.'

import Mathlib
import Definitions.hex_72.hex_34.Def_HypergraphUnreliability_FPRAS_EulerSampler
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

theorem lemma_7_3_one_draw {α : Type} [Fintype α] (cats : List (ℚ × α)) (d : α) (q C : ℕ)
    (hnn : ∀ c ∈ cats, 0 ≤ c.1) (hsum : (cats.map Prod.fst).sum = 1) (hC : cats.length ≤ C) :
    tvDist (fixedBitLaw cats d q) (fun y => ((categoryMass cats y : ℚ) : ℝ)) ≤
      (C : ℝ) * (1 / 2 : ℝ) ^ q := by sorry

end HypergraphUnreliability.FPRAS
