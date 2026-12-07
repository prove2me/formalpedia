-- Prove2me | Theorems.hex_6b.hex_95.Thm_SqueezeSense_corollary_16
-- name    : SqueezeSense.corollary_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:02.582741+00:00
-- url     : https://prove2.me/theorems/6b952c9a-a020-5263-9868-65d03d6c7f37
-- title:
--   Corollary 16 — exponential separation in the CV Learning Parity problem
-- statement:
--   Let $z$ be the squeezing parameter (a function of the pattern size $T$, with $z\ge1$) and $\varphi$ any pulse shape.
--   1. If $z=o(\sqrt{\log T})$, all Gaussian protocols with squeezing bounded by $z$ that solve the CV Learning Parity problem are inefficient: their sensing time is at least $\exp(T^{1-o(1)})$.
--   2. If $z=\omega(\sqrt{\log T})$, some Gaussian protocol with squeezing bounded by $z$ solves the CV Learning Parity problem efficiently, with computational time polynomial in $T$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - reading: z = ω(√log T), z = o(√log T), sensing/computational time poly(T), exp(T^{1−o(1)}) → squeezing schedule z : ℕ → [1, ∞); z(T)/√(log T) → ∞ resp. → 0; poly(T) as ∃ k, C with the time ≤ C·T^k for every T ≥ 1; exp(T^{1−o(1)}) as ∃ ε(T) → 0 and T₀ with T_sensing ≥ exp(T^{1−ε(T)}) for all T ≥ T₀; reason: standard meaning of the asymptotic notation, made explicit
--   - reading: computational time: total running time including classical post-processing (Definition 12, no cost model) → S + one elementary operation per outcome test + the number of steps of a Mathlib Turing.FinTM2 machine that computes the answer from the tested bits (preceded by an advice string of the protocol's constants and, for Problem 17, by s̄); one machine and one bound for all T (and z); only readout protocols (fixed experiments, one elementary test per outcome) are given a computational time; reason: the paper fixes no cost model; this one counts exactly the operations of the paper's post-processing (one threshold per outcome, then F₂ linear algebra or counting on bits) and keeps the bound uniform in T
--   - reading: computational time polynomial in T (resp. O(T_sensing)) for each T → one decoding machine, one exponent k and one constant C (resp. K) for all T and z in the stated range; reason: polynomial running time of an algorithm is uniform in the input size
-- source:
--   arXiv:2609.38678v1, Corollary 16, p. 41

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- Corollary 16 (exponential separation in the CV Learning Parity problem), for a squeezing
schedule `z(T) ≥ 1`: if `z = o(√log T)`, every Gaussian protocol with squeezing bounded by `z(T)`
that solves Problem 14 uses sensing time at least `exp(T^{1-o(1)})`; if `z = ω(√log T)`, some
Gaussian protocol with squeezing bounded by `z(T)` solves it with computational time polynomial
in `T`. -/
theorem corollary_16 (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T) :
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree (Fin T → Bool)),
          IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves14 T (pulsedSig φ) G →
            Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S) ∧
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
      ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
        ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          ∃ (exps : List GaussExp) (test : BitTest) (dec : List Bool → Fin T → Bool)
            (adv : List Bool),
            IsGaussProtocol (zf T) (exps.map GaussExp.dur).sum (pulsedSig φ)
                (readoutTree test exps dec) ∧
              Solves14 T (pulsedSig φ) (readoutTree test exps dec) ∧
              CompTimeLe (ι := Unit) (exps.map GaussExp.dur).sum exps.length (fun _ bs => adv ++ bs)
                (fun _ bs => List.ofFn (dec bs)) tm ein eout (C * (T : ℝ) ^ k)) := by sorry

end SqueezeSense
