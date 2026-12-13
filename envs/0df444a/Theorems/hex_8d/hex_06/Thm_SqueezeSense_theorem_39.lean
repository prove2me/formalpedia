-- Prove2me | Theorems.hex_8d.hex_06.Thm_SqueezeSense_theorem_39
-- name    : SqueezeSense.theorem_39
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:34.192675+00:00
-- url     : https://prove2.me/theorems/8d0625a2-88d7-5049-a5b1-f4035fa1cbeb
-- title:
--   Theorem 39 — sensing-time lower bound for CV Learning Parity (Problems 14 and 17)
-- statement:
--   Let $T\in\mathbb N_+$, $z\ge1$ and let $\varphi$ be any pulse shape satisfying (E3). If a Gaussian protocol with squeezing bounded by $z$ solves Problem 14, or Problem 17, with success probability at least $2/3$ using total sensing time $T_{\mathrm{sensing}}$, then
--   $$T_{\mathrm{sensing}}\ge T\Big[\frac13\exp\Big(\frac{e^{-3z^2}}{90}T\Big)-1\Big].$$
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - encoding: after the reveal of s̄ the learner decides whether s = 0 or s = s̄ → the answer of the sensing phase is a decision rule a : {0,1}^T → Bool applied to the revealed s̄ (true = 's = s̄'); reason: a post-processing that uses s̄ is exactly a function of the transcript and of s̄
-- source:
--   arXiv:2609.38678v1, Theorem 39, p. 83

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Theorem 39: for `T ≥ 1`, `z ≥ 1` and every pulse shape `φ`, every Gaussian protocol with
squeezing bounded by `z` that solves Problem 14 (resp. Problem 17) with success probability at
least `2/3` uses sensing time `T_sensing ≥ T[(1/3) exp(e^{-3z²} T / 90) - 1]`. -/
theorem theorem_39 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    (∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves14 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
    (∀ (S : ℝ) (G : GTree ((Fin T → Bool) → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves17 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) := by sorry

end SqueezeSense
