-- Prove2me | Theorems.hex_b2.hex_8f.Thm_DownstreamSwap_lemma_4
-- name    : DownstreamSwap.lemma_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:59.704115+00:00
-- url     : https://prove2.me/theorems/b28f9efe-1dfe-5455-b880-ed142f26856a
-- title:
--   Lemma 4 — high-probability bias bound on realized forecasts for every forecaster with the Theorem-3 guarantee
-- statement:
--   For every constant $c_0$ there is $c>0$ (depending only on $c_0$) such that the following holds. Let $d\ge1$, $C\subseteq[0,1]^d$ convex and compact, $\mathcal C_\epsilon$ an $\ell_\infty$-net of $C$ with resolution $\epsilon$, $\mathcal E$ a finite collection of subsets of $\mathcal C_\epsilon$, $T\ge1$, $\delta>0$, and $F$ a forecaster drawing $\hat y_t\sim p_t\in\Delta\mathcal C_\epsilon$ ($p_t$ a function of $\pi_{t-1}$) that has the Theorem-3 guarantee with constant $c_0$ for $\mathcal E$. Then for every adaptive, randomized adversary with outcomes in $C$, with probability at least $1-\delta$ over both, for every $S\in\mathcal E$:
--   $$\Big\|\sum_{t=1}^T1[\hat y_t\in S](\hat y_t-y_t)\Big\|_\infty\le c\Big(\ln\tfrac{d|\mathcal E|T}{\delta}+\sqrt{\ln\tfrac{d|\mathcal E|T}{\delta}\,n_T(S)}+\epsilon T\Big),\qquad n_T(S)=\sum_tp_t(S).$$
--
--   Differences from the source:
--   - generalization: the algorithm of Noarov et al. (2025) (Theorem 3's algorithm, not defined in the paper) → every forecaster whose round distributions are concentrated on C_ε and which has the Theorem-3 guarantee with constant c₀ along every transcript (HasThm3Guarantee); c depends only on c₀; reason: the proof (p. 21) uses only Theorem 3's guarantee; the named algorithm has it, so the Lean statement specializes to the paper's
--   - encoding: forecasting algorithm based on π_{t−1}; (possibly adaptive and randomized) adversary mapping transcripts to outcomes → forecaster and adversary are history-dependent Markov kernels (Strategy) with values in C; given π_{t−1} the forecast and the outcome are drawn independently; law F A T is the law of π_T; reason: the protocol of Section 1.1 (the adversary sees π_{t−1}, not the realized ŷ_t, and may randomize); against a forecaster without hidden state an adversary with private memory induces the same transcript law as a history kernel
--   - encoding: with probability at least 1 − δ → the (outer) measure of the failure event is at most δ; reason: equal for measurable events and never weaker otherwise
--   - encoding: c a universal constant; δ the failure probability → ∃ c > 0 chosen first (after c₀); δ > 0; T ≥ 1; E ⊆ subsets of C_ε; n_T(S) = Σ_t p_t(S) with the realized p_t; reason: c₀ is Theorem 3's universal O(·) constant, so c is universal as well
--   - reading: The algorithm can be implemented with per-round running time scaling polynomially in d, |E|, and T → not stated; reason: a claim about the cited algorithm with no cost model in the paper; recorded as an unresolved obstruction in HARD.md
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 4, p. 11

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol
import Definitions.hex_af.hex_e6.Def_DownstreamSwap_Thm3Guarantee

namespace DownstreamSwap

open MeasureTheory ProbabilityTheory

/-- **Lemma 4** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 4, p. 11; restated p. 21). Let `C ⊆ [0,1]^d` be a convex
prediction–outcome space and `E` a finite collection of subsets. For any (possibly adaptive and
randomized) adversary producing `y_t ∈ C` as a function of `π_{t−1}`, the algorithm of Noarov et
al. (2025) draws predictions `ŷ_t ∈ C_ε` from `p_t ∈ Δ C_ε` such that with probability at least
`1 − δ`, for every `S ∈ E`,
`‖∑_t 1[ŷ_t ∈ S](ŷ_t − y_t)‖_∞ ≤ c (ln(d|E|T/δ) + √(ln(d|E|T/δ) n_T(S)) + εT)`, where the
probability is over both the adversary and the forecaster, `n_T(S) = E_{ŷ'_t ∼ p_t} ∑_t
1[ŷ'_t ∈ S]`, and `c` is a universal constant.

**Formalization Note.**
* "The algorithm of Noarov et al." is not defined in the paper; only its guarantee (Theorem 3,
  p. 9) is used. The lemma is stated for **every** forecaster `F` whose round distributions `p_t`
  are concentrated on the `ℓ∞`-net `C_ε` and which has the Theorem-3 guarantee with constant `c₀`
  (`HasThm3Guarantee`); the named algorithm is one such forecaster. `c` depends only on `c₀`
  (both universal in the paper) and is chosen before everything else.
* `E` is a finite family of subsets of `C_ε`; `n_T(S) = ∑_t p_t(S)` with the realized `p_t`.
* `C` is convex, compact, inside `[0,1]^d` (Section 1.1); `d ≥ 1`, `T ≥ 1`, `δ > 0`; the failure
  event (some `S ∈ E` violates the bound) has probability at most `δ`.
* The per-round running-time clause is not formalized (no cost model; recorded in `HARD.md`).
-/
theorem lemma_4 :
    ∀ c₀ : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ C : Set (Fin d → ℝ), Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∀ (ε : ℝ) (Cε : Finset (Fin d → ℝ)), IsLinftyNet C Cε ε →
      ∀ E : Finset (Set (Fin d → ℝ)), (∀ S ∈ E, S ⊆ (↑Cε : Set (Fin d → ℝ))) →
      ∀ T : ℕ, 1 ≤ T → ∀ δ : ℝ, 0 < δ →
      ∀ F : Strategy d, IsStrategyIn (↑Cε : Set (Fin d → ℝ)) F →
        HasThm3Guarantee C Cε E ε c₀ T F →
      ∀ A : Strategy d, IsStrategyIn C A →
        law F A T {π | ∃ S ∈ E,
            c * (Real.log ((d : ℝ) * E.card * T / δ) +
              Real.sqrt (Real.log ((d : ℝ) * E.card * T / δ) * nT F π S) + ε * T) <
            bias π S} ≤ ENNReal.ofReal δ := by sorry

end DownstreamSwap
