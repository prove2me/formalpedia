-- Prove2me | Theorems.hex_77.hex_ab.Thm_HarrowThesis_UnitaryGates_lemma_2_7
-- name    : HarrowThesis.UnitaryGates.lemma_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:40:54.811774+00:00
-- url     : https://prove2.me/theorems/77ab6b77-5cd7-51f2-9aef-d729960f6436
-- title:
--   Lemma 2.7 (corrected: trace-norm error of the reduced states, squared error of the vectors) — finite-entropy states are approximated by finite-Schmidt-rank states with error $o(1/\log\mathrm{Sch})$
-- statement:
--   Let $|\psi\rangle\in\ell^2(\mathbb N)\otimes\ell^2(\mathbb N)$ have a countable Schmidt decomposition $|\psi\rangle=\sum_i\sqrt{\lambda_i}|\alpha_i\rangle|\beta_i\rangle$ ($\lambda_i\ge0$, $\sum_i\lambda_i=1$, orthonormal $(\alpha_i)$, $(\beta_i)$) with $E(\psi)=\sum_i-\lambda_i\log\lambda_i<\infty$. Then there are unit vectors $|\phi_1\rangle,|\phi_2\rangle,\dots$ and integers $r_n$ such that each $\phi_n$ is a sum of $r_n$ product vectors (finite Schmidt number $\mathrm{Sch}(\phi_n)\le r_n$), $\|\psi-\phi_n\|_2\to0$, $\|\psi-\phi_n\|_2^2\log r_n\to0$ and $\|\psi_A-(\phi_n)_A\|_1\log r_n\to0$ as $n\to\infty$, where $\psi_A=\operatorname{Tr}_B|\psi\rangle\langle\psi|$ and $\|\cdot\|_1$ is the trace norm on $\ell^2(\mathbb N)$.
--
--   Differences from the source:
--   - correction: ‖ψ − ϕ_n‖₁ log Sch(ϕ_n) → 0, with ‖ψ − ϕ_n‖₁ the trace distance of the pure states (the proof sets δ_n := ½‖ψ − ϕ_n‖₁ = Σ_{i>n} λ_i) → ‖ψ_A − (ϕ_n)_A‖₁ · log r_n → 0 for Alice's reduced states, and ‖ψ − ϕ_n‖₂² · log r_n → 0 for the vectors (the error squared), together with ‖ψ − ϕ_n‖₂ → 0; reason: the identity δ_n = Σ_{i>n} λ_i in the proof holds for the reduced states (for the truncations ‖ψ_A − (ϕ_n)_A‖₁ = 2Σ_{i>n}λ_i) but not for the pure states, whose trace distance is 2√(Σ_{i>n}λ_i). As printed the lemma is false: for λ_i ∝ 1/(i (ln i)³) (i ≥ 3), E(ψ) < ∞, yet every ϕ of Schmidt rank r has ‖ψ − ϕ‖₁ ≥ 2√(Σ_{i>r}λ_i) ~ c/ln r, so ‖ψ − ϕ_n‖₁ log Sch(ϕ_n) stays bounded away from 0 along any approximating sequence (DISPROOF.md). The book's proof establishes the reduced-state statement (δ_n log n → 0 by (2.10)); for the truncations ‖ψ − ϕ_n‖₂² = 2(1 − √(1 − δ_n)) ≤ 2δ_n, so the squared vector error times log n also → 0. Exponent 2 is sharp: for λ_i ∝ 1/(i (ln i)^{2+2s}) with small s > 0 (still E(ψ) < ∞) the error to the power a < 2 times log Sch does not → 0, so no exponent below 2 holds for every ψ
--   - encoding: any bipartite state |ψ⟩ of possibly infinite-dimensional H_A ⊗ H_B with E(ψ) < ∞ → ψ ∈ ℓ²(ℕ × ℕ) = ℓ²(ℕ) ⊗ ℓ²(ℕ) given with a countable Schmidt decomposition (λ, α, β) as hypothesis data; E(ψ) = Σ_i −λ_i log λ_i; reason: every separable H_A, H_B embeds isometrically in ℓ²(ℕ), and every state has a countable Schmidt decomposition (the proof starts from it); the spectrum of Tr_B ψ is {λ_i}, so E(ψ) is that series
--   - encoding: finite Schmidt number Sch(ϕ_n) and the factor log Sch(ϕ_n) → ϕ_n a sum of r_n product vectors and the factor log r_n; reason: Sch(ϕ_n) ≤ r_n, so the Lean conclusion implies the book's; conversely r_n = Sch(ϕ_n) is allowed
--   - reading: "can be approximated by a series of states" → ‖ψ − ϕ_n‖₂ → 0 (in ℝ≥0∞); reason: approximation of a vector; without it the product condition would be met by product states (log 1 = 0)
--   - encoding: trace norm on an infinite-dimensional space → traceNormInf: supremum over N of the trace norms of the N × N compressions, in [0, ∞]; reason: equals Tr √(X†X) on trace-class operators (compressions are contractions in ‖·‖₁ and converge); errors are computed in ℝ≥0∞, no junk values
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 2.7, p. 58

import Mathlib
import Definitions.hex_73.hex_72.Def_HarrowThesis_UnitaryGates_InfSchmidt

open scoped Matrix ComplexOrder ComplexConjugate ENNReal Topology

namespace HarrowThesis.UnitaryGates

/-- **Lemma 2.7** (corrected: the trace-norm error is that of Alice's reduced states, and the
error of the vectors enters squared), Harrow, arXiv:quant-ph/0512255v1, pp. 58–59. Any bipartite
state `|ψ⟩ ∈ ℓ²(ℕ) ⊗ ℓ²(ℕ)` with countable Schmidt decomposition `Σ_i √λ_i |α_i⟩|β_i⟩` and
`E(ψ) = Σ_i −λ_i log λ_i < ∞` is approximated by unit vectors `|ϕ_1⟩, |ϕ_2⟩, …`, each a sum of
finitely many (`r_n`) product vectors (so `Sch(ϕ_n) ≤ r_n < ∞`), with `‖ψ − ϕ_n‖₂ → 0`,
`‖ψ − ϕ_n‖₂² · log r_n → 0` and `‖ψ_A − (ϕ_n)_A‖₁ · log r_n → 0`, where
`ψ_A = Tr_B |ψ⟩⟨ψ|`. -/
theorem lemma_2_7 (ψ : ℕ × ℕ → ℂ) (lam : ℕ → ℝ) (α β : ℕ → ℕ → ℂ)
    (hψ : HasCountableSchmidt ψ lam α β) (hE : HasFiniteEntanglement lam) :
    ∃ (ϕ : ℕ → ℕ × ℕ → ℂ) (r : ℕ → ℕ),
      (∀ n, l2NormSqInf (ϕ n) = 1) ∧ (∀ n, IsSumOfProducts (ϕ n) (r n)) ∧
      Filter.Tendsto (fun n => l2NormSqInf (ψ - ϕ n)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun n => l2NormSqInf (ψ - ϕ n) * ENNReal.ofReal (Real.logb 2 (r n)))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun n => traceNormInf (reducedFstInf ψ - reducedFstInf (ϕ n)) *
          ENNReal.ofReal (Real.logb 2 (r n)))
        Filter.atTop (𝓝 0) := by sorry

end HarrowThesis.UnitaryGates
