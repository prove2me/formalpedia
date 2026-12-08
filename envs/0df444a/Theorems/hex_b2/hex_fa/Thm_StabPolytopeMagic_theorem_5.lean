-- Prove2me | Theorems.hex_b2.hex_fa.Thm_StabPolytopeMagic_theorem_5
-- name    : StabPolytopeMagic.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:26.236806+00:00
-- url     : https://prove2.me/theorems/b2fa8d35-8f61-5c8d-968d-ae2006fb8370
-- title:
--   Theorem 5 — certifying the magic of $\rho\sim\pi_{d,k}$ with constant probability from $M$ fixed observables requires $M=\Omega(k)$
-- statement:
--   **Theorem 5 (Difficulty of single-copy magic detection).** Let $\rho\sim\pi_{d,k}$, $d=2^n$. Any single-copy linear detection protocol based on fixed observables that certifies the magic of $\rho$ with constant probability requires
--   $$M=\Omega(k)\qquad(15)$$
--   observables. Explicitly: for every $p_0>0$ there is $c>0$ such that for all $n\ge1$, $k\ge1$, $M$, all Hermitian observables $O_1,\dots,O_M$ and every decision rule on their exact expectation values that never certifies the values of a state in $\mathrm{STAB}_n$, if the rule certifies $\rho\sim\pi_{d,k}$ with probability at least $p_0$, then $M\ge c\,k$.
--
--   Differences from the source:
--   - reading: "certifies the magic of ρ with constant probability requires M = Ω(k)" → for every p₀ > 0 there is c > 0, independent of n, k, M, the observables and the protocol, with M ≥ c·k whenever the success probability is ≥ p₀; reason: p₀ is the constant of App. E, Eq. (E5) ("a constant p₀ > 0 independent of d and k"); Ω(k) is a constant independent of the system size (p. 2)
--   - reading: protocol "may process these values arbitrarily, but it can certify magic only if no mixture of stabilizer states is compatible with all of them" (p. 4) → an arbitrary predicate cert on ℝ^M applied to (Re Tr(O_i ρ))_i, with cert false on the values of every σ ∈ STAB_n; reason: the protocol class of p. 4: observables fixed before ρ, exact values, arbitrary post-processing, soundness against every stabilizer mixture
--   - generalization: success probability of a protocol → π_{d,k} applied to the set {ρ | cert(values of ρ)} with no measurability requirement on cert (outer measure if it is not measurable); reason: covers every protocol, measurable or not; for a measurable rule it is the success probability
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Theorem 5, p. 4

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Theorem 5 (Difficulty of single-copy magic detection), arXiv:2609.03944v3, p. 4. Let
`ρ ∼ π_{d,k}`. Any single-copy linear detection protocol based on `M` fixed observables that
certifies the magic of `ρ` with constant probability `p₀ > 0` requires `M = Ω(k)` (Eq. (15)): for
every `p₀ > 0` there is `c > 0`, independent of `n`, `k`, `M`, the observables and the protocol, such
that every sound protocol succeeding with probability at least `p₀` has `M ≥ c k`. -/
theorem theorem_5 (p₀ : ℝ) (hp₀ : 0 < p₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k M : ℕ, 1 ≤ n → 1 ≤ k →
      ∀ O : Fin M → Mat n, (∀ i, (O i).IsHermitian) →
      ∀ cert : (Fin M → ℝ) → Prop, IsSoundProtocol O cert →
        p₀ ≤ (inducedMeasure (QAlgorithms.Qubits n) k {ρ | cert (expectations O ρ)}).toReal →
        c * (k : ℝ) ≤ (M : ℝ) := by sorry

end StabPolytopeMagic
