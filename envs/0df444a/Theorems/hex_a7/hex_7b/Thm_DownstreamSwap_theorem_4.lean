-- Prove2me | Theorems.hex_a7.hex_7b.Thm_DownstreamSwap_theorem_4
-- name    : DownstreamSwap.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:41.525414+00:00
-- url     : https://prove2.me/theorems/a77b4475-5460-54f5-bdad-a4f936292254
-- title:
--   Theorem 4 — an oblivious forecaster with $\mathrm{MDSR}(k)\le C_dk^{\lceil d/2\rceil/2}\sqrt{T\ln(T/\delta)}$ for all $k$ at once (corrected: $T=1$ excluded when $\dim\operatorname{aff}C\ge3$)
-- statement:
--   For every $d\ge1$ there is $C_d>0$ such that for every $T\ge1$ and every nonempty convex compact $C\subseteq[0,1]^d$ with $T\ge2$ or $\dim\operatorname{aff}C\le2$, there is a forecaster (using only $d$, $C$, $T$) such that for every adaptive, randomized adversary and every $\delta>0$: with probability at least $1-\delta$, simultaneously for all $k\ge1$,
--   $$\mathrm{MDSR}_{\pi_T}(k)\le C_d\,k^{\lceil d/2\rceil/2}\sqrt{T\ln(T/\delta)}.$$
--
--   Differences from the source:
--   - reading: the unbiased predictions algorithm of Noarov et al. (2025) instantiated with E = {E_σ}_{σ∈S_ε} and ε = 1/T² → there exists a forecaster depending only on d, C and T (chosen before the adversary, δ and k); reason: the paper does not define the cited algorithm; its informal Theorem 1 (p. 3) states the result existentially ('There is a forecasting algorithm'); obliviousness to k and δ is kept by the quantifier order
--   - correction: any horizon T ≥ 1 → T ≥ 1, and T ≥ 2 whenever the affine dimension of C (finrank of vectorSpan C) is at least 3; reason: at T = 1 with C of affine dimension j ≥ 3 (e.g. C = [0,1]^d, d ≥ 3), C contains m^j pairwise disjoint small balls of its affine hull of radius proportional to 1/m; one has p_1-mass ≤ m^{−j}; y_1 at its centre forces MDSR(2) ≥ κ_C/m with probability ≥ 1 − m^{−j}, while for δ = 1 − 2m^{−j} the bound C_d·2^{⌈d/2⌉/2}·√(ln(1/δ)) = O(m^{−j/2}) is below κ_C/m for m large; see DISPROOF.md. Only these cases are excluded: at T = 1 with affine dimension ≤ 2 the printed claim holds (the uniform forecaster on C puts mass ≥ λ² on y + λ(C − y), where MDSR ≤ λ/(1 − λ)) and is kept
--   - encoding: C_d a constant depending only on d → ∃ C_d > 0 chosen after d and before T, C, the forecaster, the adversary, δ and k; ⌈d/2⌉ = (d + 1) / 2 in ℕ, real exponent ⌈d/2⌉/2; reason: the constant depends only on d
--   - encoding: prediction space C ⊆ [0,1]^d → C nonempty, convex, compact, C ⊆ [0,1]^d; d ≥ 1; reason: Section 1.1's prediction space is convex and compact; a forecaster with values in C exists only if C is nonempty
--   - encoding: forecasting algorithm based on π_{t−1}; (possibly adaptive and randomized) adversary mapping transcripts to outcomes → forecaster and adversary are history-dependent Markov kernels (Strategy) with values in C; given π_{t−1} the forecast and the outcome are drawn independently; law F A T is the law of π_T; reason: the protocol of Section 1.1 (the adversary sees π_{t−1}, not the realized ŷ_t, and may randomize); against a forecaster without hidden state an adversary with private memory induces the same transcript law as a history kernel
--   - encoding: with probability at least 1 − δ → the (outer) measure of the failure event is at most δ; the good event also says the transcript lies in C; reason: equal for measurable events and never weaker otherwise; the transcript lies in C almost surely, and the clause rules out the junk value of the real supremum outside C
--   - encoding: MDSR(k) = max over u : [k] × C → [0,1] → real ⨆ over utilities Fin k → (Fin d → ℝ) → ℝ affine on C with values in [0,1] on C; actions Fin k with k ≥ 1 and smallest-index tie-break; reason: on transcripts in C the values are nonempty and bounded by T, so the supremum is the paper's max over the (relabelled) action set [k]
--   - reading: Moreover, the forecasts can be made with per-round running time polynomial in T^{d³} → not stated; reason: a claim about the cited algorithm with no cost model in the paper; recorded as an unresolved obstruction in HARD.md
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Theorem 4, p. 9

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

open MeasureTheory ProbabilityTheory

/-- **Theorem 4** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Theorem 4, p. 9). Consider a prediction space `C ⊆ [0,1]^d`. For any
(possibly adaptive and randomized) adversary, with probability at least `1 − δ` the following holds
simultaneously for all `k`: `MDSR(k) ≤ C_d k^{⌈d/2⌉/2} √(T ln(T/δ))`, where `C_d` depends only on
`d`.

**Formalization Note.**
* The paper states the bound for "the unbiased predictions algorithm of Noarov et al. (2025)
  instantiated with `E = {E_σ}_{σ ∈ S_ε}` and `ε = 1/T²`", an algorithm it does not define. The
  statement is existential over forecasters, as the paper's informal version (Theorem 1, p. 3)
  says ("There is a forecasting algorithm"). The forecaster may use `d`, `C` and `T` only: it is
  chosen before `δ`, and the bound holds for every `k` inside one event (the algorithm is
  oblivious to the agents).
* No Lipschitz constant appears: the paper absorbs `L ≤ d√d` into `C_d` after the affine
  normalization of Appendix A.5 (Lemma 13), so the forecaster may work in normalized coordinates.
* `C_d > 0` is chosen after `d` and before `T`, `C`, the adversary, `δ` and `k`.
* `⌈d/2⌉ = (d + 1) / 2` (natural division); the exponent `⌈d/2⌉/2` is real.
* Boundary correction at `T = 1`: the statement assumes `T ≥ 1` and excludes only the horizon
  `T = 1` for prediction spaces of affine dimension at least `3` (`finrank (vectorSpan C) ≥ 3`).
  There the right-hand side `C_d k^{…} √(ln(1/δ))` tends to `0` as `δ → 1` faster than the
  forecaster's mass near the adversary's point, so an adversary forces `MDSR(2)` above the bound
  with probability close to `1` (see `DISPROOF.md`). At `T = 1` with affine dimension at most `2`
  the printed claim is kept (it holds: the uniform forecaster on `C` puts mass `≥ λ²` on
  `y + λ(C − y)`, where `MDSR ≤ λ/(1 − λ)`).
* `δ > 0` as printed (for `δ ≥ 1` the claim is trivial). The failure event is bounded by `δ`.
* The per-round running-time clause (polynomial in `T^{d³}`) is not formalized: there is no cost
  model for the cited algorithm (recorded in `HARD.md`).
-/
theorem theorem_4 :
    ∀ d : ℕ, 1 ≤ d → ∃ Cd : ℝ, 0 < Cd ∧ ∀ T : ℕ, 1 ≤ T →
      ∀ C : Set (Fin d → ℝ), C.Nonempty → Convex ℝ C → IsCompact C → C ⊆ cube d →
      (2 ≤ T ∨ Module.finrank ℝ (vectorSpan ℝ C) ≤ 2) →
      ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
        ∀ δ : ℝ, 0 < δ →
          law F A T {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
              ∀ (k : ℕ) [NeZero k], mdsr C k π ≤
                Cd * (k : ℝ) ^ ((((d + 1) / 2 : ℕ) : ℝ) / 2) * Real.sqrt (T * Real.log (T / δ)))} ≤
            ENNReal.ofReal δ := by sorry

end DownstreamSwap
