-- Prove2me | Theorems.hex_96.hex_8f.Thm_OLOBidRobust_lemma_5
-- name    : OLOBidRobust.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:56.920413+00:00
-- url     : https://prove2.me/theorems/968f2aca-84bc-5cb7-bea5-6a33a6ccd685
-- title:
--   Lemma 5 — for s = s_{q, F̂_t}: u(s | F̂_t, h) = u(q' | F̂_t, h) and ‖q − q'‖₁ ≤ 2α(t, δ)
-- statement:
--   Lemma 5. Let $K\ge1$, $0<\varepsilon\le1/K$, $t\ge1$, $\delta\in(0,1)$, $V_1,\dots,V_t$ distinct samples in $(0,1)$ and $\hat F_t$ the CDF (7) with $\alpha(t,\delta)$. For $q\in Q$ and a competing bid $h$, let $s=s_{q,\hat F_t}$ (Algorithm 2) and $q'_i=\mathbb P_{v\sim\hat F_t}(s(v)=b_{i-1})$. Then $u(s\mid\hat F_t,h)=u(q'\mid\hat F_t,h)$ and $\|q-q'\|_1\le2\alpha(t,\delta)$.
--
--   Differences from the source:
--   - generalization: 'in the context of Lemma 3' (on the event of Lemma 3) → every t distinct samples in (0,1); reason: the proof uses only (8), which holds deterministically for such samples (as corrected in Lemma 3); the event of Lemma 3 is a special case
--   - encoding: the distribution with CDF F̂_t → any probability measure ν on ℝ with cdf ν = hatF V α(t, δ) everywhere; reason: F̂_t is a CDF (0 below 0, 1 from 1 on, non-decreasing, right-continuous), so ν exists and is unique
--   - encoding: s_q: b_0 on [0, F⁻(q_1)], b_i on (F⁻(∑_{ℓ≤i} q_ℓ), F⁻(∑_{ℓ≤i+1} q_ℓ)] for i ∈ [K] → sQ F q v = the largest i with F⁻(∑_{ℓ≤i} q_ℓ) < v (0 if none), which also bids b_K on (F⁻(∑_{ℓ≤K} q_ℓ), 1]; reason: the printed intervals stop at F⁻(1), which may be < 1, so s_q must be extended; the extension is Algorithm 2's convention (p. 14) and changes s_q only on an F-null set
--   - encoding: Q = Δ_{K+1} with coordinates q_1, …, q_{K+1}, q_j the probability of bid b_{j−1}; d ∈ Δ_{K+1} indexed 0..K → q : Fin (K+1) → ℝ in stdSimplex, Lean coordinate m is the source's q_{m+1} (the probability of b_m); d : Fin (K+1) → ℝ in stdSimplex; reason: Lean convention; same objects
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Lemma 5, p. 17 (PDF 19)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_3c.hex_77.Def_OLOBidRobust_Unknown

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Lemma 5, arXiv:2602.12253v2, p. 17 (PDF 19). Bids `b_i = i ε` with `K ≥ 1`, `0 < ε ≤ 1/K`;
`t ≥ 1`, `δ ∈ (0, 1)`, and `t` distinct samples in `(0, 1)`; `F̂_t` is (7) with `α(t, δ)` and `ν` is
the distribution with CDF `F̂_t`. For `q ∈ Q` and a competing bid `h`, let `s = s_{q, F̂_t}`
(Algorithm 2) and `q'_i = P_{v∼F̂_t}(s(v) = b_{i−1})`. Then `u(s | F̂_t, h) = u(q' | F̂_t, h)` and
`‖q − q'‖_1 ≤ 2 α(t, δ)`. -/
theorem lemma_5 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (V : Fin t → ℝ) (hV : SamplesGood V)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ x, cdf ν x = hatF V (alpha t δ) x)
    (q : Fin (K + 1) → ℝ) (hq : q ∈ QSet K) (h : Fin (K + 1)) :
    uSb ν ε (sQ (hatF V (alpha t δ)) q) h =
        uQb (hatF V (alpha t δ)) ε (qS ν (sQ (hatF V (alpha t δ)) q)) h ∧
      ∑ j, |q j - qS ν (sQ (hatF V (alpha t δ)) q) j| ≤ 2 * alpha t δ := by sorry

end OLOBidRobust
