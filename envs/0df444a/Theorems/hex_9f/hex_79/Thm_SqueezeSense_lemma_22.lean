-- Prove2me | Theorems.hex_9f.hex_79.Thm_SqueezeSense_lemma_22
-- name    : SqueezeSense.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:10.170554+00:00
-- url     : https://prove2.me/theorems/9f7972d6-b154-5baa-9a76-55d4b0db1ee8
-- title:
--   Lemma 22 — reduction to piecewise-constant signals
-- statement:
--   Fix $T\in\mathbb N_+$, $z\ge1$ and a pulse shape $\varphi$ satisfying (E3). If a Gaussian protocol with squeezing bounded by $z$ uses sensing time $S$ for the pulsed signal $f(t)=\sum_i m_i\varphi(t-i+1)$, then there is a Gaussian protocol with the same squeezing bound for the piecewise-constant signal $f_{\mathrm{step}}(t)=\sum_i m_i\mathbf 1_{[i-1,i)}(t)$, with sensing time $S_{\mathrm{step}}$ satisfying
--   $$\Big\lceil\frac{S_{\mathrm{step}}}{T}\Big\rceil=\Big\lceil\frac{S}{T}\Big\rceil,$$
--   whose answer has the same distribution as the original one for every coefficient sequence; in particular it solves each of the sensing problems with the same success probability.
--
--   This removes the pulse shape from the lower-bound analysis.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - generalization: same success probability in one of our sensing problems → same answer distribution (same expected reward E[g(answer)] for every g) for every coefficient sequence m; reason: pointwise equality in m implies equality of the success probability for every block law, in particular for Problems 14, 17 and 19
-- source:
--   arXiv:2609.38678v1, Lemma 22, p. 46

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 22 (reduction to piecewise-constant signals): for `T ≥ 1`, `z ≥ 1` and a pulse shape `φ`
satisfying (E3), every Gaussian protocol with squeezing bounded by `z` and sensing time `S` for the
pulsed signal can be turned into a Gaussian protocol with the same squeezing bound for the
piecewise-constant signal `f_step`, with sensing time `S_step` satisfying
`⌈S_step / T⌉ = ⌈S / T⌉`, whose answer distribution coincides with the original one for every
coefficient sequence (hence the same success probability in each of the sensing problems). -/
theorem lemma_22 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ)
    {α : Type} (S : ℝ) (G : GTree α) (hG : IsGaussProtocol z S (pulsedSig φ) G) :
    ∃ (S' : ℝ) (G' : GTree α), IsGaussProtocol z S' stepSig G' ∧
      ⌈S' / T⌉ = ⌈S / T⌉ ∧
      ∀ (m : ℕ → ℝ) (g : α → ENNReal), G'.acc (stepSig m) g 0 = G.acc (pulsedSig φ m) g 0 := by sorry

end SqueezeSense
