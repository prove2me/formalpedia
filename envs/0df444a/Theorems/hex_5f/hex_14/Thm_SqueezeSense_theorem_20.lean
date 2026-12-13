-- Prove2me | Theorems.hex_5f.hex_14.Thm_SqueezeSense_theorem_20
-- name    : SqueezeSense.theorem_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:02.36619+00:00
-- url     : https://prove2.me/theorems/5f14bfe0-c1b8-560b-a578-d817757d33d5
-- title:
--   Theorem 20 — complexity of the CV Hypothesis Testing problem
-- statement:
--   Let $T\in\mathbb N_+$, $z\ge1$, $c\in[T]$, let $p,q$ be two distinct distributions on $\{0,1\}^T$ whose marginals on every subset of at most $T-c$ coordinates coincide, and let $\varphi$ be any pulse shape.
--   1. Every Gaussian protocol with squeezing bounded by $z$ that solves Problem 19 must use sensing time
--   $$T_{\mathrm{sensing}}\ge T\left(\frac{\frac23\exp\big(\frac{e^{-25z^2}}{30}(T-(c-1))\big)}{\|p-q\|_1\sum_{r=0}^{c-1}\binom Tr}-1\right)\qquad\text{(G2)}.$$
--   2. Conversely, some Gaussian protocol with squeezing bounded by $z$ solves it with sensing time
--   $$T_{\mathrm{sensing}}\le\frac{12T\exp\big(4Te^{-z^2/4}\big)}{\|p-q\|_1^2}\qquad\text{(G3)}.$$
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - encoding: decision D̂ ∈ {P, Q} → Boolean answer, false = p and true = q; reason: naming of the two hypotheses
--   - reading: 'solves Problem 19' → each hypothesis p (answer false) and q (answer true) is identified with probability at least 2/3; reason: the success criterion of Problem 19 (worst case over the two hypotheses)
-- source:
--   arXiv:2609.38678v1, Theorem 20, p. 44

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- Theorem 20 (complexity of the CV Hypothesis Testing problem). Let `T ≥ 1`, `z ≥ 1`, `c ∈ [T]`,
and `p ≠ q` distributions on `{0,1}^T` whose marginals on every set of at most `T - c` coordinates
coincide. For every pulse shape: (G2) every Gaussian protocol with squeezing bounded by `z` that
solves Problem 19 uses
`T_sensing ≥ T((2/3) exp((e^{-25z²}/30)(T - (c-1))) / (‖p - q‖₁ Σ_{r=0}^{c-1} C(T, r)) - 1)`;
(G3) some Gaussian protocol with squeezing bounded by `z` solves it with
`T_sensing ≤ 12 T exp(4 T e^{-z²/4}) / ‖p - q‖₁²`. -/
theorem theorem_20 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T)
    (p q : PMF (Fin T → Bool)) (hne : p ≠ q) (hpq : MatchingMarginals (T - c) p q)
    (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    (∀ (S : ℝ) (G : GTree Bool), IsGaussProtocol z S (pulsedSig φ) G →
      Solves19 T (pulsedSig φ) p q G → (T : ℝ) * (2 / 3 * Real.exp (Real.exp (-25 * z ^ 2) / 30 * ((T : ℝ) - (c - 1))) /
        (l1Dist p q * ∑ r ∈ Finset.range c, (T.choose r : ℝ)) - 1) ≤ S) ∧
    ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol z S (pulsedSig φ) G ∧
      Solves19 T (pulsedSig φ) p q G ∧
      S ≤ 12 * T * Real.exp (4 * T * Real.exp (-z ^ 2 / 4)) / l1Dist p q ^ 2 := by sorry

end SqueezeSense
