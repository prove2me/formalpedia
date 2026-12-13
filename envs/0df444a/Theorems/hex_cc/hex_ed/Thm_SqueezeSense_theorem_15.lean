-- Prove2me | Theorems.hex_cc.hex_ed.Thm_SqueezeSense_theorem_15
-- name    : SqueezeSense.theorem_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:59.660917+00:00
-- url     : https://prove2.me/theorems/cced6b1a-8aaf-5e14-9630-ac274d0c9988
-- title:
--   Theorem 15 — complexity of the CV Learning Parity problem
-- statement:
--   Let $T\in\mathbb N_+$ be the pattern size, $z\ge1$ the squeezing parameter, and $\varphi$ any pulse shape satisfying (E3).
--   1. Every Gaussian protocol with squeezing bounded by $z$ that solves the CV Learning Parity problem must use sensing time
--   $$T_{\mathrm{sensing}}\ge T\Big[\frac13\exp\Big(\frac{e^{-3z^2}}{90}T\Big)-1\Big]\qquad\text{(F3)}.$$
--   2. Conversely, some Gaussian protocol with squeezing bounded by $z$ solves it using sensing time
--   $$T_{\mathrm{sensing}}=T\Big\lceil8\log\big(3\cdot2^T\big)\exp\big(4e^{-z^2/4}T\big)\Big\rceil\qquad\text{(F4)}.$$
--   3. Moreover, if $z\ge2\sqrt{2\log(10T)}$, some Gaussian protocol with squeezing bounded by $z$ solves it with computational time polynomial in $T$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - reading: computational time: total running time including classical post-processing (Definition 12, no cost model) → S + one elementary operation per outcome test + the number of steps of a Mathlib Turing.FinTM2 machine that computes the answer from the tested bits (preceded by an advice string of the protocol's constants and, for Problem 17, by s̄); one machine and one bound for all T (and z); only readout protocols (fixed experiments, one elementary test per outcome) are given a computational time; reason: the paper fixes no cost model; this one counts exactly the operations of the paper's post-processing (one threshold per outcome, then F₂ linear algebra or counting on bits) and keeps the bound uniform in T
--   - reading: computational time polynomial in T (resp. O(T_sensing)) for each T → one decoding machine, one exponent k and one constant C (resp. K) for all T and z in the stated range; reason: polynomial running time of an algorithm is uniform in the input size
-- source:
--   arXiv:2609.38678v1, Theorem 15, p. 40

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- Theorem 15 (complexity of the CV Learning Parity problem). For `T ≥ 1`, `z ≥ 1` and every pulse
shape: (F3) every Gaussian protocol with squeezing bounded by `z` that solves Problem 14 uses
`T_sensing ≥ T[(1/3) exp(e^{-3z²} T / 90) - 1]`; (F4) some Gaussian protocol with squeezing bounded
by `z` solves it with `T_sensing = T ⌈8 log(3·2^T) exp(4 e^{-z²/4} T)⌉`. Moreover, if
`z ≥ 2√(2 log(10T))`, some Gaussian protocol with squeezing bounded by `z` solves it with
computational time polynomial in `T` (uniformly: one decoding machine, one polynomial bound). -/
theorem theorem_15 :
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      (∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
        Solves14 T (pulsedSig φ) G → (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
      ∃ G : GTree (Fin T → Bool),
        IsGaussProtocol z ((T : ℝ) *
            ⌈8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T)⌉₊)
          (pulsedSig φ) G ∧ Solves14 T (pulsedSig φ) G) ∧
    ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          ∃ (exps : List GaussExp) (test : BitTest) (dec : List Bool → Fin T → Bool)
            (adv : List Bool),
            IsGaussProtocol z (exps.map GaussExp.dur).sum (pulsedSig φ) (readoutTree test exps dec) ∧
              Solves14 T (pulsedSig φ) (readoutTree test exps dec) ∧
              CompTimeLe (ι := Unit) (exps.map GaussExp.dur).sum exps.length (fun _ bs => adv ++ bs)
                (fun _ bs => List.ofFn (dec bs)) tm ein eout (C * (T : ℝ) ^ k) := by sorry

end SqueezeSense
