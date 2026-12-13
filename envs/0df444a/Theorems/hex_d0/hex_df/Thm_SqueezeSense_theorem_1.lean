-- Prove2me | Theorems.hex_d0.hex_df.Thm_SqueezeSense_theorem_1
-- name    : SqueezeSense.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:05.743653+00:00
-- url     : https://prove2.me/theorems/d0dff198-7988-573f-bb35-75c6c84d5120
-- title:
--   Theorem 1 — exponential separations in sensing time-varying signals with a single squeezed mode
-- statement:
--   For both the CV Learning Parity Problem (Problem 1) and the CV Hypothesis Testing Problem (Problem 2) with pattern size $T$, and for every pulse shape $\varphi$ satisfying (E3), the following hold, where the squeezing $z\ge1$ may depend on $T$:
--   1. if $z=\omega(\sqrt{\log T})$, there exists a Gaussian sensing protocol with squeezing bounded by $z$ that solves the problem with sensing time $\mathrm{poly}(T)$;
--   2. if $z=o(\sqrt{\log T})$, any Gaussian sensing protocol with squeezing bounded by $z$ that solves the problem must use sensing time at least $\exp(T^{1-o(1)})$ (footnote 4).
--
--   For the CV Hypothesis Testing Problem the hypotheses are those of Problem 2: $c_T\in[T]$ with $c_T=O(T^{0.99})$, distributions $P_T,Q_T$ on $\{0,1\}^T$ whose marginals are identical on any choice of at most $T-c_T$ bits, and $\mathrm{TV}(P_T,Q_T)\ge1/\mathrm{poly}(T)$.
--
--   Thus the squeezing scale $\sqrt{\log T}$ separates polynomial from exponential sensing time, for both tasks.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - encoding: decision D̂ ∈ {P, Q} → Boolean answer, false = p and true = q; reason: naming of the two hypotheses
--   - reading: 'solves Problem 19' → each hypothesis p (answer false) and q (answer true) is identified with probability at least 2/3; reason: the success criterion of Problem 19 (worst case over the two hypotheses)
--   - reading: z = ω(√log T), z = o(√log T), sensing/computational time poly(T), exp(T^{1−o(1)}) → squeezing schedule z : ℕ → [1, ∞); z(T)/√(log T) → ∞ resp. → 0; poly(T) as ∃ k, C with the time ≤ C·T^k for every T ≥ 1; exp(T^{1−o(1)}) as ∃ ε(T) → 0 and T₀ with T_sensing ≥ exp(T^{1−ε(T)}) for all T ≥ T₀; reason: standard meaning of the asymptotic notation, made explicit
--   - reading: item 2: 'must use sensing time exp(T)' → sensing time at least exp(T^{1−ε(T)}) with ε(T) → 0; reason: footnote 4 of the theorem makes the claim precise as exp(T^{1−o(1)}); the paper proves this and not exp(Ω(T)), since the exponent carries the factor e^{−O(z²)} = T^{−o(1)}
-- source:
--   arXiv:2609.38678v1, Theorem 1, p. 6

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- Theorem 1 (exponential separations in sensing time-varying signals with a single squeezed
mode), for a squeezing schedule `z(T) ≥ 1` and every pulse shape. For the CV Learning Parity
Problem and for the CV Hypothesis Testing Problem (Problem 2: `c_T ∈ [T]`, `c_T = O(T^{0.99})`,
marginals of `P_T`, `Q_T` identical on any `≤ T - c_T` bits, `TV(P_T, Q_T) ≥ 1/poly(T)`):
1. if `z = ω(√log T)`, some Gaussian protocol with squeezing bounded by `z(T)` solves the problem
   with sensing time `poly(T)`;
2. if `z = o(√log T)`, every Gaussian protocol with squeezing bounded by `z(T)` that solves the
   problem uses sensing time at least `exp(T^{1-o(1)})` (footnote 4). -/
theorem theorem_1 (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T) :
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
      ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
        ∃ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
          Solves14 T (pulsedSig φ) G ∧ S ≤ C * (T : ℝ) ^ k) ∧
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree (Fin T → Bool)),
          IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves14 T (pulsedSig φ) G →
            Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S) ∧
    ∀ (c : ℕ → ℕ) (p q : (T : ℕ) → PMF (Fin T → Bool)), Problem2Family c p q →
      (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
        ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
            Solves19 T (pulsedSig φ) (p T) (q T) G ∧ S ≤ C * (T : ℝ) ^ k) ∧
      (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0) →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
          ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree Bool),
            IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves19 T (pulsedSig φ) (p T) (q T) G →
              Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S) := by sorry

end SqueezeSense
