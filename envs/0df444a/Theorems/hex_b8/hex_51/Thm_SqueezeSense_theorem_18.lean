-- Prove2me | Theorems.hex_b8.hex_51.Thm_SqueezeSense_theorem_18
-- name    : SqueezeSense.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:02.16466+00:00
-- url     : https://prove2.me/theorems/b851698a-5925-54a5-82bf-e4f5b2ec49d4
-- title:
--   Theorem 18 — complexity of CV Learning Parity with partially revealed information
-- statement:
--   Let $T\in\mathbb N_+$, $z\ge1$ and $\varphi$ any pulse shape satisfying (E3).
--   1. Every Gaussian protocol with squeezing bounded by $z$ that solves Problem 17 must use sensing time
--   $$T_{\mathrm{sensing}}\ge T\Big[\frac13\exp\Big(\frac{e^{-3z^2}}{90}T\Big)-1\Big]\qquad\text{(F5)}.$$
--   2. Conversely, some Gaussian protocol with squeezing bounded by $z$ solves Problem 17 using sensing time
--   $$T_{\mathrm{sensing}}=10T\exp\big(4e^{-z^2/4}T\big)\qquad\text{(F6)}$$
--   and computational time $O(T_{\mathrm{sensing}})$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - encoding: after the reveal of s̄ the learner decides whether s = 0 or s = s̄ → the answer of the sensing phase is a decision rule a : {0,1}^T → Bool applied to the revealed s̄ (true = 's = s̄'); reason: a post-processing that uses s̄ is exactly a function of the transcript and of s̄
--   - reading: computational time: total running time including classical post-processing (Definition 12, no cost model) → S + one elementary operation per outcome test + the number of steps of a Mathlib Turing.FinTM2 machine that computes the answer from the tested bits (preceded by an advice string of the protocol's constants and, for Problem 17, by s̄); one machine and one bound for all T (and z); only readout protocols (fixed experiments, one elementary test per outcome) are given a computational time; reason: the paper fixes no cost model; this one counts exactly the operations of the paper's post-processing (one threshold per outcome, then F₂ linear algebra or counting on bits) and keeps the bound uniform in T
--   - reading: computational time polynomial in T (resp. O(T_sensing)) for each T → one decoding machine, one exponent k and one constant C (resp. K) for all T and z in the stated range; reason: polynomial running time of an algorithm is uniform in the input size
-- source:
--   arXiv:2609.38678v1, Theorem 18, p. 42

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- Theorem 18 (complexity of CV Learning Parity with partially revealed information). For
`T ≥ 1`, `z ≥ 1` and every pulse shape: (F5) every Gaussian protocol with squeezing bounded by `z`
that solves Problem 17 uses `T_sensing ≥ T[(1/3) exp(e^{-3z²} T / 90) - 1]`; conversely some
Gaussian protocol with squeezing bounded by `z` solves it with sensing time
`T_sensing = 10 T exp(4 e^{-z²/4} T)` (F6) and computational time `O(T_sensing)` (one decoding
machine and one constant for all `T`, `z`). -/
theorem theorem_18 :
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      ∀ (S : ℝ) (G : GTree ((Fin T → Bool) → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
        Solves17 T (pulsedSig φ) G → (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
    ∃ (K : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
        ∃ (exps : List GaussExp) (test : BitTest) (dec : List Bool → (Fin T → Bool) → Bool)
          (adv : List Bool),
          IsGaussProtocol z (10 * T * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T)) (pulsedSig φ)
              (readoutTree test exps dec) ∧
            Solves17 T (pulsedSig φ) (readoutTree test exps dec) ∧
            CompTimeLe (ι := Fin T → Bool) (10 * T * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T))
              exps.length (fun sbar bs => adv ++ List.ofFn sbar ++ bs) (fun sbar bs => [dec bs sbar])
              tm ein eout (K * (10 * T * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T))) := by sorry

end SqueezeSense
