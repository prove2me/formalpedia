-- Prove2me | Theorems.hex_7b.hex_47.Thm_SqueezeSense_theorem_53
-- name    : SqueezeSense.theorem_53
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:33.610852+00:00
-- url     : https://prove2.me/theorems/7b479b85-573b-55b7-b5d0-73c03da305b6
-- title:
--   Theorem 53 — the improved coherent protocol at $z=1$ (corrected: the $O((\log T)^2)$ clause is stated for $T\ge2$)
-- statement:
--   For every $T\in\mathbb N_+$ and squeezing $z=1$, the improved protocol of Section I.2.a, run on $n=\lceil64\log(3\cdot2^T)/p_0\rceil$ blocks with $p_0=2^{-T}e^{-\log^2(4T)/(4z^2)}/\big(\sqrt{2\pi}(1+\log(4T)/(\sqrt2z))\big)$ (I27), solves Problem 14 with success probability at least $2/3$ using sensing time $nT$ with
--   $$T_{\mathrm{sensing}}\le T+64\sqrt{2\pi}\,T\,2^T\log(3\cdot2^T)\Big(1+\frac{\log(4T)}{\sqrt2}\Big)\exp\Big(\frac{\log^2(4T)}{4}\Big)\qquad\text{(I28)};$$
--   in particular $T_{\mathrm{sensing}}\le2^T\exp\big(O((\log T)^2)\big)$ (I24), i.e. there is $C$ with $T_{\mathrm{sensing}}\le2^Te^{C(\log T)^2}$ for all $T\ge2$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - reading: the block count n of the protocol ('a fixed number n of independent blocks') → n = ⌈64 log(3·2^T)/p₀⌉, the proof's choice (p. 109); reason: the theorem's sensing time is that of the proof's n
--   - correction: T_sensing ≤ 2^T exp(O((log T)²)) for every T ∈ ℕ+ → the explicit bound (I28) for every T ≥ 1, and the O-clause for T ≥ 2; reason: at T = 1, (log T)² = 0, so the O-clause would read T_sensing ≤ 2, while n·T = ⌈64 log 6 / p₀⌉ ≥ 1000; the explicit (I28) proved on p. 109 covers T = 1, and the asymptotic clause is meant for large T
-- source:
--   arXiv:2609.38678v1, Theorem 53, p. 106

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Theorem 53: for every `T ≥ 1` and squeezing `z = 1`, the improved protocol of Section I.2.a with
`n = ⌈64 log(3·2^T)/p₀⌉` blocks (`p₀` from (I27)) solves Problem 14 with success probability at
least `2/3` using sensing time `nT` bounded by (I28),
`T + 64√(2π) T 2^T log(3·2^T) (1 + log(4T)/√2) exp(log²(4T)/4)`; in particular
`T_sensing ≤ 2^T exp(O((log T)²))` (I24). -/
theorem theorem_53 :
    (∀ (T : ℕ), 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      IsGaussProtocol 1 ((nImproved T 1 * T : ℕ) : ℝ) (pulsedSig φ) (improvedTree 1 T (nImproved T 1) []) ∧
        Solves14 T (pulsedSig φ) (improvedTree 1 T (nImproved T 1) []) ∧
        ((nImproved T 1 * T : ℕ) : ℝ) ≤
          T + 64 * Real.sqrt (2 * Real.pi) * T * 2 ^ T * Real.log (3 * 2 ^ T) *
            (1 + Real.log (4 * T) / Real.sqrt 2) * Real.exp (Real.log (4 * T) ^ 2 / 4)) ∧
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T →
      ((nImproved T 1 * T : ℕ) : ℝ) ≤ 2 ^ T * Real.exp (C * Real.log T ^ 2) := by sorry

end SqueezeSense
