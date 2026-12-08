-- Prove2me | Theorems.hex_ab.hex_13.Thm_CovariantLearning_theorem_10
-- name    : CovariantLearning.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:23.931481+00:00
-- url     : https://prove2.me/theorems/ab135be7-2f1d-5a64-91f3-e2d592320313
-- title:
--   Theorem 10 — permutation-covariant channels via random dilation: diamond O_d((k^{d⁴−1}+k^{(d−1)(d+2)/2}log η⁻¹)/ε²), Choi O_d((k^{d⁴−(d²+1)/2}+log η⁻¹)/ε²), O_d(poly) gates
-- statement:
--   **Theorem 10** (learning permutation-covariant channels in diamond and Choi trace distance via random dilation), arXiv:2609.39280v1, pp. 32-33. For every fixed finite universal gate set and every `d ≥ 2` there are `C, c > 0` such that for all `k ≥ 1`, `0 < ε ≤ 1`, `0 < η ≤ 1/2`: (diamond) a parallel protocol with `n ≤ C (k^{d⁴-1} + k^{(d-1)(d+2)/2} log η⁻¹)/ε²` calls outputs a channel `Λ̂` with `Prob[d_⋄(Λ, Λ̂) ≥ ε] ≤ η` for every `Λ ∈ PCovChan_{k,d}`, and it is realized by a parallel query circuit with at most `C (k + ε⁻¹ + log η⁻¹ + 2)^c` gates (classical post-processing included) whose decoded output satisfies the same guarantee; (Choi) the same with `n ≤ C (k^{d⁴-(d²+1)/2} + log η⁻¹)/ε²` and `d_tr(ρ_Λ, ρ_Λ̂) ≥ ε`.
--
--   Differences from the source:
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - encoding: an estimate Λ̂ (a channel) → the estimate is reported by its Choi operator J, Λ̂ = choiToMap J, and the law gives no mass to non-channel J; reason: Choi–Jamiołkowski is a bijection between channels and their Choi operators
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - encoding: gate complexity with no computational model fixed → circuits of one- and two-qubit gates over any finite universal gate set gs (constants depend on gs), ⌈log₂ d⌉-qubit binary registers, clean ancillas, final computational-basis measurement, NAND post-processing counted, fixed-point outputs; reason: the paper fixes no model; the standard model changes only constants and polynomial factors
--   - encoding: n parallel queries to the unknown map in a circuit → each query acts on an encoded register and outputs |0⟩ outside the input code space; reason: a fixed CPTP extension; protocols query on code states, so it is never used by correct protocols
--   - encoding: outputs a (classical description of an) estimate → the circuit output is decoded from fixed-point bits as a matrix (Choi matrix or isometry in a fixed explicit layout); the guarantee is stated for the decoded matrix, which need not be exactly a channel/isometry; reason: finite-precision classical descriptions; the ideal clause separately requires exact channel/isometry outputs
--   - encoding: classical description of a permutation-covariant channel → Choi matrix decoded from its coordinates in the orbit-sum basis of operators invariant under simultaneous permutation of the k input-output site pairs (explicit index Σ_i (k+1)^{code_i}); reason: writing the full d^{2k}-dimensional Choi matrix would cost exponential output; the orbit-sum coordinates are a polynomial-size explicit description
-- source:
--   arXiv:2609.39280v1, Theorem 10, p. 32

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 10** (learning permutation-covariant channels in diamond and Choi trace distance via
random dilation), arXiv:2609.39280v1, pp. 32-33. For every fixed finite universal gate set and every
`d ≥ 2` there are `C, c > 0` such that for all `k ≥ 1`, `0 < ε ≤ 1`, `0 < η ≤ 1/2`:
(diamond) a parallel protocol with `n ≤ C (k^{d⁴-1} + k^{(d-1)(d+2)/2} log η⁻¹)/ε²` calls outputs a
channel `Λ̂` with `Prob[d_⋄(Λ, Λ̂) ≥ ε] ≤ η` for every `Λ ∈ PCovChan_{k,d}`, and it is realized by a
parallel query circuit with at most `C (k + ε⁻¹ + log η⁻¹ + 2)^c` gates (classical post-processing
included) whose decoded output satisfies the same guarantee; (Choi) the same with
`n ≤ C (k^{d⁴-(d²+1)/2} + log η⁻¹)/ε²` and `d_tr(ρ_Λ, ρ_Λ̂) ≥ ε`. -/
theorem theorem_10 (gs : Set Gate) (hgs : IsFiniteUniversal gs) (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ ε η : ℝ, 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 / 2 →
      ((∃ n : ℕ, (n : ℝ) ≤ C * ((k : ℝ) ^ (d ^ 4 - 1) +
              (k : ℝ) ^ (((d : ℝ) - 1) * (d + 2) / 2) * Real.log (1 / η)) / ε ^ 2 ∧
          ∃ (r : ℕ) (P : ParProtocol (Fin k → Fin d) (Fin k → Fin d) n r
              (Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)),
            ∀ Λc ∈ PCovChan k d, P.law Λc {J | ¬ IsChoiOfChannel J} = 0 ∧
              P.law Λc {J | ε ≤ dDiamond Λc (choiToMap J)} ≤ ENNReal.ofReal η) ∧
        (∃ n : ℕ, (n : ℝ) ≤ C * ((k : ℝ) ^ (d ^ 4 - 1) +
              (k : ℝ) ^ (((d : ℝ) - 1) * (d + 2) / 2) * Real.log (1 / η)) / ε ^ 2 ∧
          ∃ (a mb L : ℕ) (Q : ParQCircuit n a (Fin k × Fin (Nat.clog 2 d)) mb), Q.Over gs ∧
            (Q.gates : ℝ) ≤ C * (k + 1 / ε + Real.log (1 / η) + 2) ^ c ∧
            ∀ Λc ∈ PCovChan k d,
              Q.law Λc (quditsEnc k d) (quditsEnc k d) (decodeChoiPerm L k d)
                {J | ε ≤ dDiamond Λc (choiToMap J)} ≤ ENNReal.ofReal η)) ∧
      ((∃ n : ℕ, (n : ℝ) ≤ C * ((k : ℝ) ^ ((d : ℝ) ^ 4 - ((d : ℝ) ^ 2 + 1) / 2) +
              Real.log (1 / η)) / ε ^ 2 ∧
          ∃ (r : ℕ) (P : ParProtocol (Fin k → Fin d) (Fin k → Fin d) n r
              (Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)),
            ∀ Λc ∈ PCovChan k d, P.law Λc {J | ¬ IsChoiOfChannel J} = 0 ∧
              P.law Λc {J | ε ≤ choiDist Λc (choiToMap J)} ≤ ENNReal.ofReal η) ∧
        (∃ n : ℕ, (n : ℝ) ≤ C * ((k : ℝ) ^ ((d : ℝ) ^ 4 - ((d : ℝ) ^ 2 + 1) / 2) +
              Real.log (1 / η)) / ε ^ 2 ∧
          ∃ (a mb L : ℕ) (Q : ParQCircuit n a (Fin k × Fin (Nat.clog 2 d)) mb), Q.Over gs ∧
            (Q.gates : ℝ) ≤ C * (k + 1 / ε + Real.log (1 / η) + 2) ^ c ∧
            ∀ Λc ∈ PCovChan k d,
              Q.law Λc (quditsEnc k d) (quditsEnc k d) (decodeChoiPerm L k d)
                {J | ε ≤ choiDist Λc (choiToMap J)} ≤ ENNReal.ofReal η)) := by sorry

end CovariantLearning
