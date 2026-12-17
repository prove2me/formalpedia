-- Prove2me | Theorems.hex_c5.hex_bb.Thm_DownstreamSwap_theorem_7
-- name    : DownstreamSwap.theorem_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:41.60227+00:00
-- url     : https://prove2.me/theorems/c5bb053f-4293-5fc6-b8af-e081542d3581
-- title:
--   Theorem 7 — a halfspace-intersection forecaster with $\mathrm{MDSR}(k)=O(kdL\sqrt{T\ln(T/\delta)})$ w.h.p. and $O(kdL\sqrt{T\ln T})$ in expectation (corrected: refuted $T=1$ cases excluded)
-- statement:
--   There is a universal $c>0$ such that for every $d\ge1$, $k\ge1$, $T\ge1$ and nonempty convex compact $C\subseteq[0,1]^d$ there is a forecaster (using $d,k,T,C$, not $\delta$) such that for every adaptive randomized adversary and every $L\ge0$ bounding the $\ell_\infty$-Lipschitz constants of the affine utilities $C\to[0,1]$: (i) if $T\ge2$, $k=1$ or $\dim\operatorname{aff}C\le2$, then for every $\delta>0$, with probability at least $1-\delta$, $\mathrm{MDSR}_{\pi_T}(k)\le c\,k\,d\,L\sqrt{T\ln(T/\delta)}$; (ii) if $T\ge2$, $k=1$ or $C$ is a single point, then $\mathbb E[\mathrm{MDSR}_{\pi_T}(k)]\le c\,k\,d\,L\sqrt{T\ln T}$.
--
--   Differences from the source:
--   - reading: Using the Unbiased Predictions algorithm of Noarov et al. (2025) with E = B_ε^(k) and ε = 1/T² → there exists a forecaster depending only on d, k, T and C (not on δ); reason: the paper does not define the cited algorithm; one algorithm serves every δ and the expectation
--   - correction: any horizon T ≥ 1 → T ≥ 1; (i) assumes T ≥ 2 ∨ k = 1 ∨ affine dimension of C ≤ 2; (ii) assumes T ≥ 2 ∨ k = 1 ∨ C a single point (finrank of vectorSpan C = 0); reason: at T = 1 with k ≥ 2 and C not a single point, the bound in (ii) is c·k·d·L·√(1·ln 1) = 0 although an adversary choosing y_1 with p_1({y_1}) < 1 forces E[MDSR(2)] > 0 against every forecaster; at T = 1 with k ≥ 2 and C of affine dimension ≥ 3 the covering argument of Theorem 4 defeats (i) as δ → 1; see DISPROOF.md. Only these cases are excluded: MDSR(1) = 0, a single-point C has MDSR = 0, and for affine dimension ≤ 2 the uniform forecaster on C meets (i) at T = 1
--   - encoding: O(kdL√(T ln(T/δ))) and O(kdL√(T ln T)) → c·k·d·L·√(T·ln(T/δ)) and c·k·d·L·√(T·ln T) with one universal c > 0 chosen first; reason: the O(·) constants are universal
--   - encoding: in expectation, MDSR is O(kdL√(T ln T)) → some measurable g ≥ ofReal(MDSR) a.e. has ∫⁻ g ≤ ofReal(c k d L √(T ln T)) (an upper integral); reason: equals E[MDSR] ≤ … when MDSR is measurable and is never weaker otherwise; measurability of a supremum over uncountably many agents is not assumed
--   - encoding: prediction space C ⊆ [0,1]^d → C nonempty, convex, compact, C ⊆ [0,1]^d; d ≥ 1; reason: Section 1.1's prediction space is convex and compact; a forecaster with values in C exists only if C is nonempty
--   - encoding: forecasting algorithm based on π_{t−1}; (possibly adaptive and randomized) adversary mapping transcripts to outcomes → forecaster and adversary are history-dependent Markov kernels (Strategy) with values in C; given π_{t−1} the forecast and the outcome are drawn independently; law F A T is the law of π_T; reason: the protocol of Section 1.1 (the adversary sees π_{t−1}, not the realized ŷ_t, and may randomize); against a forecaster without hidden state an adversary with private memory induces the same transcript law as a history kernel
--   - encoding: with probability at least 1 − δ → the (outer) measure of the failure event is at most δ; the good event also says the transcript lies in C; reason: equal for measurable events and never weaker otherwise; the transcript lies in C almost surely, and the clause rules out the junk value of the real supremum outside C
--   - encoding: L the ℓ∞-Lipschitz constant of the utilities in the outcome → any L ≥ 0 such that every affine f : C → [0,1] is L-Lipschitz on C in the sup norm (IsLipBound), quantified after the forecaster; reason: p. 3 defines L as an upper bound on these Lipschitz constants; the forecaster does not know L
--   - encoding: MDSR(k) = max over u : [k] × C → [0,1] → real ⨆ over utilities Fin k → (Fin d → ℝ) → ℝ affine on C with values in [0,1] on C; actions Fin k with k ≥ 1 and smallest-index tie-break; reason: on transcripts in C the values are nonempty and bounded by T, so the supremum is the paper's max over the (relabelled) action set [k]
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Theorem 7, p. 25

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

open MeasureTheory ProbabilityTheory

/-- **Theorem 7** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Theorem 7, p. 25). Consider a prediction space `C ⊆ [0,1]^d`. Using the
Unbiased Predictions algorithm of Noarov et al. (2025) with `E = B_ε^(k)` and `ε = 1/T²`, for any
`δ > 0`, with probability at least `1 − δ`, `MDSR_{π_T}(k) = O(k d L √(T ln(T/δ)))`. Therefore, in
expectation, the maximum swap regret across all bounded utility agents with at most `k` actions is
`O(k d L √(T ln T))`.

**Formalization Note.**
* Existential over forecasters (the cited algorithm is not defined in the paper): the forecaster
  may use `d`, `k`, `T` and `C`, not `δ` (one algorithm serves every `δ` and the expectation).
* The `O(·)` constants are one explicit universal `c > 0`, chosen before `d`, `k`, `T`, `C`.
* `L ≥ 0` is any upper bound on the `ℓ∞`-Lipschitz constants of the affine utilities
  `C → [0,1]` (p. 3), quantified after the forecaster.
* (i) bounds the failure probability by `δ` for every `δ > 0`; the good event contains "the
  transcript lies in `C`".
* (ii) The expectation bound is stated with an upper integral: some measurable `g ≥ MDSR`
  (a.e.) has `∫⁻ g ≤ c k d L √(T ln T)`. This is `E[MDSR] ≤ …` when `MDSR` is measurable and never
  weaker otherwise (no measurability of the supremum over uncountably many agents is assumed).
* Boundary correction at `T = 1` (see `DISPROOF.md`); `T ≥ 1` is assumed and only the refuted
  cases are excluded. (i) is excluded only at `T = 1` with `k ≥ 2` and `C` of affine dimension at
  least `3`: there the bound tends to `0` as `δ → 1` faster than the forecaster's mass near the
  adversary's point. (ii) is excluded only at `T = 1` with `k ≥ 2` and `C` not a single point:
  there the bound is `0` (`ln 1 = 0`) while every forecaster leaves positive expected regret.
  The other `T = 1` cases are kept as printed (`MDSR(1) = 0`; a single point has `MDSR = 0`;
  for affine dimension `≤ 2` the uniform forecaster on `C` meets (i)).
-/
theorem theorem_7 :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) [NeZero k] (T : ℕ), 1 ≤ T →
      ∀ C : Set (Fin d → ℝ), C.Nonempty → Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
        ∀ L : ℝ, 0 ≤ L → IsLipBound C L →
          ((2 ≤ T ∨ k = 1 ∨ Module.finrank ℝ (vectorSpan ℝ C) ≤ 2) → ∀ δ : ℝ, 0 < δ →
            law F A T {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
                mdsr C k π ≤ c * k * d * L * Real.sqrt (T * Real.log (T / δ)))} ≤
              ENNReal.ofReal δ) ∧
          ((2 ≤ T ∨ k = 1 ∨ Module.finrank ℝ (vectorSpan ℝ C) = 0) →
            ∃ g : (Fin T → (Fin d → ℝ) × (Fin d → ℝ)) → ENNReal, Measurable g ∧
            (∀ᵐ π ∂(law F A T), ENNReal.ofReal (mdsr C k π) ≤ g π) ∧
            ∫⁻ π, g π ∂(law F A T) ≤
              ENNReal.ofReal (c * k * d * L * Real.sqrt (T * Real.log T))) := by sorry

end DownstreamSwap
