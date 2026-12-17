-- Prove2me | Theorems.hex_d4.hex_26.Thm_DownstreamSwap_lemma_5
-- name    : DownstreamSwap.lemma_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:04.926348+00:00
-- url     : https://prove2.me/theorems/d4267fab-a728-5432-8b08-c4da2a95bc9d
-- title:
--   Lemma 5 — with $\epsilon=1/T^2$, disjoint biases sum to $O(\sqrt{|R|T\ln(d|\mathcal E|T/\delta)})$ (corrected: refuted $T=1$ cases excluded)
-- statement:
--   For every constant $c_0$ there is $c'>0$ (depending only on $c_0$) such that: for $d\ge1$, $C\subseteq[0,1]^d$ convex and compact, $T\ge1$, an $\ell_\infty$-net $\mathcal C_\epsilon$ of $C$ with $\epsilon=1/T^2$, a finite collection $\mathcal E$ of subsets of $\mathcal C_\epsilon$ such that, when $T=1$ and $d|\mathcal E|=1$, $C$ is a single point or the set in $\mathcal E$ is empty, $\delta>0$, a forecaster with round distributions on $\mathcal C_\epsilon$ having the Theorem-3 guarantee (constant $c_0$, $\epsilon=1/T^2$), and every adaptive randomized adversary: with probability at least $1-\delta$, for every $R\subseteq\mathcal E$ of pairwise disjoint sets,
--   $$\sum_{S\in R}\beta(S)\le c'\sqrt{|R|\,T\ln(d|\mathcal E|T/\delta)}.$$
--
--   Differences from the source:
--   - generalization: the algorithm of Noarov et al. instantiated with ε = 1/T² → every forecaster with round distributions on C_ε having the Theorem-3 guarantee with constant c₀ and ε = 1/T²; c′ depends only on c₀; reason: the proof uses only Lemma 4, which uses only Theorem 3's guarantee; the Lean statement specializes to the paper's
--   - correction: any horizon T ≥ 1 → T ≥ 1, and (T = 1 → d·|E| = 1 → C is a single point ∨ every S ∈ E is empty); reason: at T = 1, d = 1, E = {S} with S nonempty, C a non-singleton subset of [0,1]: with any C_ε ⊇ S (a 1-net), p_1 = δ_s for some s ∈ S (the guarantee holds for c₀ ≥ 1 since the ghost bias is ≤ 1 = c₀·ε) and y_1 ∈ C ∖ {s}, β(S) > 0 surely while c′√(ln(1/δ)) → 0 as δ → 1; see DISPROOF.md (e.g. C = [0,1], C_ε = {0}, E = {{0}}, y_1 = 1). Only these cases are excluded: at T = 1 with d·|E| ≥ 2 one has ln(d|E|/δ) ≥ ln 2 and the disjoint biases sum to at most 1; E = ∅ and E = {∅} are trivial; a single-point C has zero bias
--   - encoding: forecasting algorithm based on π_{t−1}; (possibly adaptive and randomized) adversary mapping transcripts to outcomes → forecaster and adversary are history-dependent Markov kernels (Strategy) with values in C; given π_{t−1} the forecast and the outcome are drawn independently; law F A T is the law of π_T; reason: the protocol of Section 1.1 (the adversary sees π_{t−1}, not the realized ŷ_t, and may randomize); against a forecaster without hidden state an adversary with private memory induces the same transcript law as a history kernel
--   - encoding: with probability at least 1 − δ → the (outer) measure of the failure event is at most δ; reason: equal for measurable events and never weaker otherwise
--   - encoding: for any set of disjoint subsets R ⊆ E → simultaneously for all R ⊆ E with (R : Set (Set _)).PairwiseDisjoint id, inside the event; δ > 0; reason: the lemma's event holds for all R at once (its proof bounds every S ∈ E on one event)
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 5, p. 12

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol
import Definitions.hex_af.hex_e6.Def_DownstreamSwap_Thm3Guarantee

namespace DownstreamSwap

open MeasureTheory ProbabilityTheory

/-- **Lemma 5** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 5, p. 12). Instantiating the algorithm with `ε = 1/T²`, with probability
at least `1 − δ`, for any set of disjoint subsets `R ⊆ E`,
`∑_{S ∈ R} β(S) ≤ c′ √(|R| T ln(d|E|T/δ))`, where `c′` is a universal constant.

**Formalization Note.**
* Same setting as Lemma 4: every forecaster with round distributions on the `ℓ∞`-net `C_ε` and the
  Theorem-3 guarantee with constant `c₀` (`HasThm3Guarantee`), here with `ε = 1/T²`; `c′` depends
  only on `c₀` and is chosen first.
* The bound holds simultaneously for every `R ⊆ E` of pairwise disjoint sets (inside the event).
* Boundary correction at `T = 1` (see `DISPROOF.md`): `T ≥ 1` is assumed and only the horizon
  `T = 1` with `d·|E| = 1`, `C` not a single point and the set of `E` nonempty is excluded. There
  the bound
  `c′ √(|R| ln(1/δ))` tends to `0` as `δ → 1`, while an adversary placing `y_1` at positive
  distance from the support of `p_1` forces `β > 0` surely. In the other `T = 1` cases the printed
  claim is kept (`ln(d|E|/δ) ≥ ln 2` for `d|E| ≥ 2`, `E = ∅` and `E = {∅}` are trivial, and a
  single-point `C` has zero bias).
* `δ > 0`; the failure event has probability at most `δ`.
-/
theorem lemma_5 :
    ∀ c₀ : ℝ, ∃ c' : ℝ, 0 < c' ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ C : Set (Fin d → ℝ), Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∀ T : ℕ, 1 ≤ T →
      ∀ Cε : Finset (Fin d → ℝ), IsLinftyNet C Cε (1 / (T : ℝ) ^ 2) →
      ∀ E : Finset (Set (Fin d → ℝ)), (∀ S ∈ E, S ⊆ (↑Cε : Set (Fin d → ℝ))) →
      (T = 1 → d * E.card = 1 → C.Subsingleton ∨ ∀ S ∈ E, S = ∅) →
      ∀ δ : ℝ, 0 < δ →
      ∀ F : Strategy d, IsStrategyIn (↑Cε : Set (Fin d → ℝ)) F →
        HasThm3Guarantee C Cε E (1 / (T : ℝ) ^ 2) c₀ T F →
      ∀ A : Strategy d, IsStrategyIn C A →
        law F A T {π | ∃ R ⊆ E, (↑R : Set (Set (Fin d → ℝ))).PairwiseDisjoint id ∧
            c' * Real.sqrt (R.card * T * Real.log ((d : ℝ) * E.card * T / δ)) <
              ∑ S ∈ R, bias π S} ≤ ENNReal.ofReal δ := by sorry

end DownstreamSwap
