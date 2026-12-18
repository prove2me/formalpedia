-- Prove2me | Theorems.hex_ce.hex_b9.Thm_AgainstProb_lemma_B_3
-- name    : AgainstProb.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:31.249404+00:00
-- url     : https://prove2.me/theorems/ceb995df-3fe8-5143-990f-fb939401a061
-- title:
--   Lemma B.3 — ε-decodability gives positive combinations of O approximating each M(F) on two states within 2ε
-- statement:
--   Let $H$ be a separable complex Hilbert space, $\mathcal M$ a set of measurements, $\mathcal O$ a set of positive operators and $\varepsilon\in\mathbb R$. Suppose $P_{\mathcal M}$ is $\varepsilon$-decodable from $\mathcal O$, and let $\rho,\sigma$ be states. Then for every $M\in\mathcal M$ there is a semi-algebra $S_M$ generating $\Sigma_M$ such that for every $F\in S_M$ some operator $N^M_F=\sum_Ec_EE$ ($c_E\ge0$, finitely many $E\in\mathcal O$) satisfies
--   $$\operatorname{tr}(N^M_F\rho)\le1+\varepsilon,\qquad\operatorname{tr}(N^M_F\sigma)\le1+\varepsilon\quad\text{(B.4)},$$
--   $$\big||\operatorname{tr}(M(F)(\rho-\sigma))|-|\operatorname{tr}(N^M_F(\rho-\sigma))|\big|\le2\varepsilon\quad\text{(B.5)}.$$
--
--   Differences from the source:
--   - encoding: N^M_F in the positive span of O → N = Σ_E c_E E for a finitely supported c ≥ 0 with support in O; reason: the positive span is the set of finite nonnegative combinations
--   - encoding: a semi-algebra → a set semiring (Mathlib IsSetSemiring) containing Ω; reason: the standard definition
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Lemma B.3, p. 21

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Lemma B.3 (arXiv:2601.18872v2, p. 21): if `P_M` is `ε`-decodable from a set `O` of positive
operators and `ρ, σ` are states, then for every `M ∈ M` there is a semi-algebra `S_M` generating
`Σ_M` such that for every `F ∈ S_M` some `N^M_F` in the positive span of `O` satisfies
`tr(N^M_F ρ) ≤ 1 + ε`, `tr(N^M_F σ) ≤ 1 + ε` (B.4) and
`| |tr(M(F)(ρ − σ))| − |tr(N^M_F (ρ − σ))| | ≤ 2ε` (B.5). -/
theorem lemma_B_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) (O : Set (H →L[ℂ] H)) (hO : ∀ E ∈ O, 0 ≤ E) (ε : ℝ)
    (hdec : Decodable (toOpSet M) O ε) (ρ σ : DensityOp H) :
    ∀ N ∈ M, ∃ S : Set (Set N.Ω), IsSemiAlgebra S ∧
      MeasurableSpace.generateFrom S = N.toOpMeasure.ms ∧
      ∀ F ∈ S, ∃ (c : (H →L[ℂ] H) →₀ ℝ) (NF : H →L[ℂ] H),
        (∀ E, 0 ≤ c E) ∧ ((c.support : Set (H →L[ℂ] H)) ⊆ O) ∧
        NF = c.sum (fun E a => a • E) ∧
        tr (NF * ρ.1) ≤ 1 + ε ∧ tr (NF * σ.1) ≤ 1 + ε ∧
        |(|tr (N.eff F * (ρ.1 - σ.1))| - |tr (NF * (ρ.1 - σ.1))|)| ≤ 2 * ε := by sorry

end AgainstProb
