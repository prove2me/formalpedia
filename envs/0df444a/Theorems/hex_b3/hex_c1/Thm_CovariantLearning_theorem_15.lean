-- Prove2me | Theorems.hex_b3.hex_c1.Thm_CovariantLearning_theorem_15
-- name    : CovariantLearning.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:54.259681+00:00
-- url     : https://prove2.me/theorems/b3c1182f-3f12-5a56-a04f-3c76e8c15869
-- title:
--   Theorem 15 — matching lower bound n = Ω_d(k^{d⁴−d²}/ε²) for permutation-covariant channels in Choi trace distance, against adaptive circuits
-- statement:
--   **Theorem 15** (matching lower bound for learning permutation-covariant channels in Choi trace distance), arXiv:2609.39280v1, p. 41. For every `d ≥ 2` there are `k₀(d)`, `ε₀(d) > 0` and `c > 0` such that for `k ≥ k₀(d)`, `0 < ε ≤ ε₀(d)`, every `n`-query learner (adaptive `n`-slot comb followed by a measurement, estimates channels) with `Prob[d_tr(ρ_Λ, ρ_Λ̂) ≤ ε] ≥ 2/3` for all `Λ ∈ PCovChan_{k,d}` has `n ≥ c k^{d⁴-d²}/ε²`.
--
--   Differences from the source:
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - reading: a quantum circuit using n queries → an n-slot quantum comb with memory ℂ^r (r arbitrary) followed by a measurement, estimates reported by Choi operators and required to be channels; reason: the most general adaptive strategy; the paper's proof (Lemma 29) works with n-slot combs
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
-- source:
--   arXiv:2609.39280v1, Theorem 15, p. 41

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 15** (matching lower bound for learning permutation-covariant channels in Choi trace
distance), arXiv:2609.39280v1, p. 41. For every `d ≥ 2` there are `k₀(d)`, `ε₀(d) > 0` and `c > 0`
such that for `k ≥ k₀(d)`, `0 < ε ≤ ε₀(d)`, every `n`-query learner (adaptive `n`-slot comb followed
by a measurement, estimates channels) with `Prob[d_tr(ρ_Λ, ρ_Λ̂) ≤ ε] ≥ 2/3` for all
`Λ ∈ PCovChan_{k,d}` has `n ≥ c k^{d⁴-d²}/ε²`. -/
theorem theorem_15 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (k₀ : ℕ) (ε₀ c : ℝ), 0 < ε₀ ∧ 0 < c ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (n r : ℕ) (S : SeqStrategy (Fin k → Fin d) (Fin k → Fin d) n r
          (Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)),
        (∀ Λc ∈ PCovChan k d, S.law Λc {J | ¬ IsChoiOfChannel J} = 0) →
        (∀ Λc ∈ PCovChan k d,
          ENNReal.ofReal (2 / 3) ≤ S.law Λc {J | choiDist Λc (choiToMap J) ≤ ε}) →
        c * (k : ℝ) ^ (d ^ 4 - d ^ 2) / ε ^ 2 ≤ n := by sorry

end CovariantLearning
